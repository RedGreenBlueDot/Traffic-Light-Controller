#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Simpang Empat Boolean (dua pasang standar: U-S dan T-B)
=======================================================
Simulasi interaktif persimpangan empat arah, lalu lintas lajur kiri.

Standar dua fase: Utara dan Selatan hijau bersamaan (pasangan U-S), lalu
Timur dan Barat hijau bersamaan (pasangan T-B). Pada hijau pasangan, semua
gerakan boleh jalan: lurus, belok kiri, dan belok kanan. Belok kiri tidak
memotong arus lain. Belok kanan memotong arus lurus dari arah berlawanan,
jadi belok kanan bersifat permisif: kendaraan berhenti di tepi kotak dan
baru masuk bila ada celah waktu (T_CELAH) dari arus lurus lawan. Saat merah
belok kanan menunggu di tepi kotak. Tiap kaki punya dua lajur masuk (lurus+kiri
di sisi kerb, belok kanan di sisi median) agar antrean belok kanan tidak
menahan kendaraan lurus.

Keadaan pengendali = (A, S1, S0):
    A    = pasangan yang dilayani: 0 = U-S, 1 = T-B
    S1S0 = 00 hijau, 01 kuning, 10 merah semua (pembersihan)

Lampu pasangan p dengan kode Ap:
    H_p = [A=Ap] . S1' S0'          hijau
    K_p = [A=Ap] . S1' S0           kuning
    M_p = (H_p + K_p)'              merah
    Interlock: H_0 . H_1 = (A' A) S1' S0' = 0.

Satu blok logika yang sama untuk kedua pasangan:
    D_p = K_p + P_p   (kendaraan di salah satu kaki pasangan, atau penyeberang)
    E_p = ada ambulans di pasangan p (lurus, kiri, atau kanan)
    Ec  = E_c (pasangan hijau)    Eo = E_c'   (pasangan lain)
    Do  = D_c' (permintaan di pasangan lain)    T = hijau minimum sudah lewat

    Mode adaptif :  G = Ec' . ( Eo + T . Do )
    Mode tetap   :  G = T
    Pasangan tujuan:  An = A'   (dengan dua pasang, tujuan selalu yang lain)

Cara pakai
----------
    python3 simpang_empat.py                  # jendela interaktif (tkinter)
    python3 simpang_empat.py --uji            # uji otomatis tanpa tampilan
    python3 simpang_empat.py --gambar a.png   # simpan gambar (butuh Pillow)

Di Linux, tkinter dipasang dengan:  sudo apt install python3-tk
"""

import argparse
import bisect
import math
import random
import sys
import time
from dataclasses import dataclass
from itertools import product

# --------------------------------------------------------------------------
# 1. Persamaan Boolean
# --------------------------------------------------------------------------

def g_awal(k, p, t):
    """Bentuk kanonik: G = K'PT + KP'T + KPT"""
    return int((not k and p and t) or (k and not p and t) or (k and p and t))


def g_sederhana(k, p, t):
    """Hasil penyederhanaan: G = T(K + P)"""
    return int(t and (k or p))


def g_adaptif(ec, eo, t, do):
    """G = Ec' . ( Eo + T . Do )"""
    return int((not ec) and (eo or (t and do)))


def g_tetap(t):
    """Mode timer tetap: sensor dan tombol diabaikan."""
    return int(t)


def tujuan_boolean(c):
    """Pasangan tujuan dari pasangan hijau c: An = A' (dua pasang)."""
    return 1 - c


SUB_BIT = {"H": (0, 0), "K": (0, 1), "M": (1, 0)}   # hijau, kuning, merah semua
NAMA_FASE = ["U-S", "T-B"]                            # dua pasang jalan


def lampu_dari_kode(a, s1, s0):
    """Keluaran 6 lampu (H, K, M untuk 2 pasang) dari kode keadaan A S1 S0."""
    hasil = {}
    for p in range(2):
        cocok = bool(a) if p else (not a)
        h = cocok and (not s1) and (not s0)
        k = cocok and (not s1) and bool(s0)
        hasil["H%d" % p] = bool(h)
        hasil["K%d" % p] = bool(k)
        hasil["M%d" % p] = not (h or k)
    return hasil


# --------------------------------------------------------------------------
# 2. Geometri dan parameter fisika (kanvas 640 x 640)
# --------------------------------------------------------------------------

W = H = 640
C = 320              # titik tengah persimpangan
ROAD = 50            # setengah lebar jalan (dua lajur per arah)
Q_R = 17             # lajur belok kanan (menyisakan median agar dua belok kanan
                     # yang berhadapan tidak bersentuhan)
Q_T = 39             # lajur lurus + kiri (dekat kerb)
S_E = C - ROAD       # posisi tepi kotak persimpangan sepanjang lajur (274)
STOP_S = S_E - 18    # garis henti
DET = 150            # panjang sensor antrean
ACC, DEC = 110.0, 200.0
MIN_GAP = 6.0
KUNING, SEMUA_MERAH = 3.0, 2.0
V_BELOK = {"L": 42.0, "R": 55.0}
T_CELAH = 3.5       # celah waktu (detik) yang dibutuhkan belok kanan dari arus lurus lawan
DT = 1.0 / 60.0


@dataclass(frozen=True)
class Pendekat:
    nama: str
    sumbu: int     # 0 = U-S, 1 = T-B
    dx: int        # arah gerak masuk
    dy: int
    ox: float      # titik pada marka tengah tempat s = 0
    oy: float

    @property
    def kiri(self):
        """Vektor ke sisi kiri pengemudi."""
        return (self.dy, -self.dx)


ARAH = [
    Pendekat("Utara",   0, 0, 1, C, 0),
    Pendekat("Selatan", 0, 0, -1, C, H),
    Pendekat("Timur",   1, -1, 0, W, C),
    Pendekat("Barat",   1, 1, 0, 0, C),
]
WARNA_MOBIL = ["#4f7cac", "#c26d4e", "#6a9f74", "#d1a64a",
               "#8b95a1", "#a24f5d", "#3f8f8b", "#7a8fb5"]
NAMA_GERAK = {"S": "lurus", "L": "kiri", "R": "kanan"}
ALASAN = {
    "darurat": "ambulans butuh fase lain (Eo)",
    "antrean": "T.Do, ada antrean atau penyeberang menunggu",
    "timer": "timer tetap habis",
}
# nama: (laju U, S, T, B per menit, % belok kanan, % belok kiri)
PRESET = {
    "Normal": ([10, 8, 14, 12], 20, 15),
    "Padat": ([24, 22, 26, 24], 20, 15),
    "Sepi": ([3, 2, 4, 3], 20, 15),
    "U-S ramai": ([28, 26, 3, 2], 20, 15),
    "Banyak kanan": ([14, 14, 14, 14], 45, 10),
}


def fmt_waktu(t):
    return "%d:%02d" % (int(t // 60), int(t % 60))


# --------------------------------------------------------------------------
# 3. Jalur kendaraan (garis lurus dan kurva Bezier di dalam persimpangan)
# --------------------------------------------------------------------------

class Jalur:
    """Poligaris dengan jarak kumulatif. s = jarak tempuh dari tepi layar."""

    def __init__(self, pts, indeks_akhir_belok=None):
        self.pts = pts
        self.cum = [0.0]
        for (x0, y0), (x1, y1) in zip(pts, pts[1:]):
            self.cum.append(self.cum[-1] + math.hypot(x1 - x0, y1 - y0))
        self.panjang = self.cum[-1]
        self.s_belok1 = (self.cum[indeks_akhir_belok]
                         if indeks_akhir_belok is not None else None)

    def pos(self, s):
        i = bisect.bisect_right(self.cum, s) - 1
        i = max(0, min(i, len(self.pts) - 2))
        (x0, y0), (x1, y1) = self.pts[i], self.pts[i + 1]
        seg = self.cum[i + 1] - self.cum[i]
        u = (s - self.cum[i]) / seg if seg > 0 else 0.0
        return (x0 + (x1 - x0) * u, y0 + (y1 - y0) * u)


def _bangun_jalur(a, gerak):
    q = Q_R if gerak == "R" else Q_T
    d = (a.dx, a.dy)
    l = a.kiri
    p0 = (a.ox + l[0] * q, a.oy + l[1] * q)
    pe = (p0[0] + d[0] * S_E, p0[1] + d[1] * S_E)
    if gerak == "S":
        ujung = (p0[0] + d[0] * W, p0[1] + d[1] * W)
        return Jalur([p0, ujung])
    dk = l if gerak == "L" else (-l[0], -l[1])     # arah keluar
    lk = (dk[1], -dk[0])                           # kiri pengemudi di jalan keluar
    # Belok kiri keluar ke lajur kerb. Belok kanan keluar ke lajur dalam (sisi
    # median) lewat lintasan menyerong, sehingga dua belok kanan yang berhadapan
    # melintas berdampingan di dua sisi titik pusat dan tidak bersilang.
    q_out = Q_R if gerak == "R" else Q_T
    faktor = 0.3 if gerak == "R" else 0.6
    px = (C + dk[0] * ROAD + lk[0] * q_out, C + dk[1] * ROAD + lk[1] * q_out)
    dv = (px[0] - pe[0], px[1] - pe[1])
    k_in = faktor * abs(dv[0] * d[0] + dv[1] * d[1])
    k_out = faktor * abs(dv[0] * dk[0] + dv[1] * dk[1])
    p1 = (pe[0] + d[0] * k_in, pe[1] + d[1] * k_in)
    p2 = (px[0] - dk[0] * k_out, px[1] - dk[1] * k_out)
    pts = [p0, pe]
    n = 20
    for i in range(1, n + 1):
        t = i / n
        u = 1 - t
        pts.append((u ** 3 * pe[0] + 3 * u * u * t * p1[0] + 3 * u * t * t * p2[0] + t ** 3 * px[0],
                    u ** 3 * pe[1] + 3 * u * u * t * p1[1] + 3 * u * t * t * p2[1] + t ** 3 * px[1]))
    akhir = len(pts) - 1
    pts.append((px[0] + dk[0] * S_E, px[1] + dk[1] * S_E))
    return Jalur(pts, akhir)


JALUR = {(i, g): _bangun_jalur(a, g) for i, a in enumerate(ARAH) for g in "SLR"}


def _zona_silang():
    """Rentang posisi s kendaraan lurus lawan yang berpotongan dengan belok kanan."""
    j = JALUR[(0, "R")]
    x_lawan = C - Q_T
    selisih, s_k = min((abs(j.pos(float(t))[0] - x_lawan), t)
                       for t in range(int(S_E), int(j.s_belok1)))
    y = j.pos(float(s_k))[1]
    s_o = H - y            # posisi s kendaraan Selatan pada titik silang itu
    return s_o - 30, s_o + 30


S_AWAL, S_AKHIR = _zona_silang()


# --------------------------------------------------------------------------
# 4. Model simulasi (tanpa tampilan)
# --------------------------------------------------------------------------

class Mobil:
    __slots__ = ("s", "v", "panjang", "lebar", "vmax", "darurat", "truk",
                 "warna", "tunggu", "terobos", "rem", "gerak", "jalur", "fase")

    def __init__(self, arah, gerak, panjang, lebar, vmax, warna, darurat=False, truk=False):
        self.s = 0.0
        self.v = 0.0
        self.panjang = panjang
        self.lebar = lebar
        self.vmax = vmax
        self.warna = warna
        self.darurat = darurat
        self.truk = truk
        self.tunggu = 0.0
        self.terobos = False   # terlalu dekat untuk berhenti saat kuning
        self.rem = False
        self.gerak = gerak
        self.jalur = JALUR[(arah, gerak)]
        self.fase = ARAH[arah].sumbu   # pasangan yang melayaninya


class Simulasi:
    def __init__(self, seed=None):
        self.rng = random.Random(seed)
        self.laju = list(PRESET["Normal"][0])   # kendaraan per menit tiap arah
        self.pct_kanan = PRESET["Normal"][1]
        self.pct_kiri = PRESET["Normal"][2]
        self.tmin = 8                            # hijau minimum fase lurus (detik)
        self.mode = "adaptif"                    # "adaptif" atau "tetap"
        self.reset()

    # ---- keadaan awal ----
    def reset(self):
        self.t = 0.0
        self.fase = 0
        self.sub = "H"
        self.t_keadaan = 0.0
        self.target = 0
        self.mobil = [[[], []] for _ in range(4)]      # [arah][lajur]
        self.ambulans_menunggu = [None] * 4
        self.pejalan = [False] * 2              # tombol penyeberang per pasangan
        self.log = []
        self.log_kotor = True
        self.sinyal = dict(D=[0] * 2, E=[0] * 2, W=[0] * 2, Ec=0, Eo=0, Do=0,
                           T=0, G=0, aktif=True, tujuan=None, tmin=self.tmin)
        self._t_cek = 0.0
        self._tumpang = set()
        self.reset_statistik()
        for _ in range(1500):          # pemanasan 25 detik
            self.langkah(DT)
        self.t = 0.0
        self.reset_statistik()
        self.log.clear()
        self.log_kotor = True

    def reset_statistik(self):
        self.lewat = 0
        self.lewat_gerak = {"S": 0, "L": 0, "R": 0}
        self.jumlah_tunggu = 0.0
        self.n_tunggu = 0
        self.siklus = 0
        self.pelanggaran = 0
        self.tabrakan = 0

    def catat(self, pesan):
        self.log.insert(0, (self.t, pesan))
        del self.log[8:]
        self.log_kotor = True

    # ---- keadaan pengendali ----
    def kode(self):
        s1, s0 = SUB_BIT[self.sub]
        return (self.fase, s1, s0)

    def lampu(self):
        return lampu_dari_kode(*self.kode())

    # ---- sensor ----
    def sensor(self):
        """Permintaan D[0..1] dan kebutuhan ambulans E[0..1], satu per pasangan.
        D_p = K_p + P_p: kendaraan di sensor (kaki mana pun di pasangan) atau penyeberang."""
        d = list(self.pejalan)
        e = [False] * 2
        for i in range(4):
            ax = ARAH[i].sumbu
            for lajur in self.mobil[i]:
                for c in lajur:
                    if STOP_S - DET <= c.s < STOP_S:
                        d[ax] = True
                    if c.darurat and c.s < S_E:
                        e[ax] = True
        return [int(x) for x in d], [int(x) for x in e]

    def antrean(self):
        return [sum(1 for lajur in self.mobil[i] for c in lajur
                    if c.s < S_E and c.v < 3) for i in range(4)]

    # ---- pengendali ----
    def _ke_kuning(self, alasan):
        self.sub = "K"
        self.t_keadaan = 0.0
        self.catat("G=1 karena %s. Kuning %s." % (ALASAN[alasan], NAMA_FASE[self.fase]))

    def _ke_hijau(self, n):
        self.fase = n
        self.sub = "H"
        self.t_keadaan = 0.0
        if n == 0:
            self.siklus += 1
        self.pejalan[n] = False
        self.catat("Hijau %s." % NAMA_FASE[n])

    def kendali(self):
        c = self.fase
        d, e = self.sensor()
        batas = self.tmin
        T = 1 if (self.sub == "H" and self.t_keadaan >= batas) else 0
        Ec = e[c]
        Eo = int(e[1 - c])
        Do = int(d[1 - c])
        w = [(e[q] if Eo else d[q]) for q in range(2)]
        tujuan = tujuan_boolean(c) if (Eo or Do) else None
        if self.mode == "adaptif":
            G = g_adaptif(Ec, Eo, T, Do)
            alasan = "darurat" if Eo else "antrean"
        else:
            G = g_tetap(T)
            alasan = "timer"
            tujuan = 1 - c
        self.sinyal = dict(D=d, E=e, W=w, Ec=Ec, Eo=Eo, Do=Do, T=T, G=G,
                           aktif=self.sub == "H", tujuan=tujuan, tmin=batas)
        if self.sub == "H":
            if G:
                self.target = tujuan
                self._ke_kuning(alasan)
        elif self.sub == "K":
            if self.t_keadaan >= KUNING:
                self.sub = "M"
                self.t_keadaan = 0.0
                self.catat("Kuning selesai. Semua merah.")
        else:
            if self.t_keadaan >= SEMUA_MERAH:
                n = self.target
                if self.mode == "adaptif" and tujuan is not None:
                    n = tujuan        # periksa ulang: ambulans bisa datang saat pembersihan
                self._ke_hijau(n)

    # ---- kejadian dari pengguna ----
    def kirim_ambulans(self, arah, gerak="S"):
        self.ambulans_menunggu[arah] = gerak

    def tekan_penyeberang(self, arah):
        if (self.fase == arah and self.sub == "H") or self.pejalan[arah]:
            return False
        self.pejalan[arah] = True
        self.catat("Tombol penyeberang di %s ditekan." % NAMA_FASE[arah])
        return True

    # ---- kendaraan ----
    def _coba_munculkan(self, i, gerak, darurat):
        lajur = self.mobil[i][1 if gerak == "R" else 0]
        if lajur and lajur[-1].s - lajur[-1].panjang < 14:
            return False
        r = self.rng
        if darurat:
            c = Mobil(i, gerak, 30, 14, 150, "#f4f6f6", darurat=True)
        elif r.random() < 0.16:
            c = Mobil(i, gerak, 36, 15, 78, "#7d8a96", truk=True)
        else:
            c = Mobil(i, gerak, 22, 13, 92 + r.random() * 22, r.choice(WARNA_MOBIL))
        c.v = min(c.vmax, lajur[-1].v) if lajur else c.vmax
        lajur.append(c)
        return True

    def _pilih_gerak(self):
        x = self.rng.random() * 100
        if x < self.pct_kanan:
            return "R"
        if x < self.pct_kanan + self.pct_kiri:
            return "L"
        return "S"

    def _munculkan(self, dt):
        for i in range(4):
            g = self.ambulans_menunggu[i]
            if g and self._coba_munculkan(i, g, True):
                self.ambulans_menunggu[i] = None
                self.catat("Ambulans %s masuk dari %s." % (NAMA_GERAK[g], ARAH[i].nama))
            if self.rng.random() < self.laju[i] / 60.0 * dt:
                self._coba_munculkan(i, self._pilih_gerak(), False)

    def _lawan_menghalangi(self, i):
        """True bila ada kendaraan lurus dari arah berlawanan yang sedang atau akan
        melewati titik silang belok kanan dalam T_CELAH detik."""
        for o in self.mobil[i ^ 1][0]:
            if o.gerak != "S" or o.s - o.panjang > S_AKHIR:
                continue
            if o.s >= S_AWAL:
                return True
            if (S_AWAL - o.s) / max(o.v, 25.0) < T_CELAH:
                return True
        return False

    def _warna_lampu(self, lampu, fase):
        if lampu["H%d" % fase]:
            return "G"
        return "Y" if lampu["K%d" % fase] else "R"

    def _gerak(self, dt, lampu):
        for i in range(4):
            for lajur in self.mobil[i]:
                for k, c in enumerate(lajur):
                    warna = self._warna_lampu(lampu, c.fase)
                    batas = math.inf
                    if k > 0 and c.s < S_E:
                        # sebelum kotak, semua kendaraan sselajur berbagi jalur
                        d = lajur[k - 1]
                        batas = d.s - d.panjang - c.s - MIN_GAP
                    for j in range(k - 1, -1, -1):
                        d = lajur[j]
                        if d.gerak == c.gerak:
                            # di dalam kotak, hanya yang searah jalur yang menghalangi
                            batas = min(batas, d.s - d.panjang - c.s - MIN_GAP)
                            break
                    if warna != "G" and c.s < STOP_S and not c.terobos:
                        jarak = max(0.0, STOP_S - c.s - 1)
                        rem = c.v * c.v / (2 * DEC)
                        if warna == "Y" and rem > jarak + 0.01:
                            c.terobos = True      # tak sempat berhenti, lanjut
                        else:
                            batas = min(batas, jarak)
                    if c.gerak == "R" and c.s < S_E:
                        # belok kanan permisif: tunggu di tepi kotak saat merah atau
                        # bila arus lurus lawan belum memberi celah
                        if warna == "R" or self._lawan_menghalangi(i):
                            batas = min(batas, max(0.0, S_E - 1 - c.s))
                    batas = max(batas, 0.0)
                    target = c.vmax if batas == math.inf else \
                        min(c.vmax, math.sqrt(2 * DEC * batas))
                    if c.gerak != "S":
                        vt = V_BELOK[c.gerak] * (1.3 if c.darurat else 1.0)
                        if c.s < S_E:
                            target = min(target, math.sqrt(vt * vt + 2 * DEC * (S_E - c.s)))
                        elif c.s < c.jalur.s_belok1:
                            target = min(target, vt)
                    v0 = c.v
                    c.v = min(target, c.v + ACC * dt) if c.v < target else target
                    c.rem = (c.v < v0 - 0.3) or c.v < 2
                    jarak_tempuh = c.v * dt
                    if batas != math.inf and jarak_tempuh > batas:
                        jarak_tempuh = batas
                    c.s += jarak_tempuh
                    if c.v < 3 and c.s < S_E:
                        c.tunggu += dt
                sisa = []
                for c in lajur:
                    if c.s - c.panjang > c.jalur.panjang:
                        self.lewat += 1
                        self.lewat_gerak[c.gerak] += 1
                        self.jumlah_tunggu += c.tunggu
                        self.n_tunggu += 1
                    else:
                        sisa.append(c)
                lajur[:] = sisa

    def periksa_tabrakan(self):
        """Hitung pasangan kendaraan yang baru mulai bertumpang tindih."""
        lingkar = []
        for i in range(4):
            for lajur in self.mobil[i]:
                for c in lajur:
                    if c.s <= 0:
                        continue
                    f = c.jalur.pos(c.s)
                    r = c.jalur.pos(c.s - c.panjang)
                    for u in (0.17, 0.5, 0.83):
                        lingkar.append((r[0] + (f[0] - r[0]) * u, r[1] + (f[1] - r[1]) * u,
                                        c.lebar * 0.5, id(c)))
        sekarang = set()
        for a in range(len(lingkar)):
            xa, ya, ra, ia = lingkar[a]
            for b in range(a + 1, len(lingkar)):
                xb, yb, rb, ib = lingkar[b]
                if ia == ib:
                    continue
                if math.hypot(xa - xb, ya - yb) < ra + rb - 1.0:
                    sekarang.add((min(ia, ib), max(ia, ib)))
        baru = sekarang - self._tumpang
        self.tabrakan += len(baru)
        self._tumpang = sekarang

    def langkah(self, dt=DT):
        self.t += dt
        self.t_keadaan += dt
        self._munculkan(dt)
        self.kendali()
        lampu = self.lampu()
        hijau = sum(1 for p in range(2) if lampu["H%d" % p])
        if hijau > 1:
            self.pelanggaran += 1
        self._gerak(dt, lampu)
        self._t_cek += dt
        if self._t_cek >= 0.2:
            self._t_cek = 0.0
            self.periksa_tabrakan()

    @property
    def rata_tunggu(self):
        return self.jumlah_tunggu / self.n_tunggu if self.n_tunggu else None


# --------------------------------------------------------------------------
# 5. Teks panel (dipakai jendela dan bisa diuji tanpa tampilan)
# --------------------------------------------------------------------------

def teks_panel_logika(sim):
    sg = sim.sinyal
    a, s1, s0 = sim.kode()
    nama_sub = {"H": "Hijau", "K": "Kuning", "M": "Merah semua, bersiap"}[sim.sub]
    lamp = sim.lampu()
    h = [int(lamp["H%d" % p]) for p in range(2)]
    if sim.mode == "adaptif":
        pers = "G = Ec' . ( Eo + T . Do )"
        sub = "  = %d' . ( %d + %d . %d ) = %d" % (sg["Ec"], sg["Eo"], sg["T"], sg["Do"], sg["G"])
    else:
        pers = "G = T"
        sub = "  = %d   (sensor dan tombol diabaikan)" % sg["T"]
    if sg["aktif"]:
        if sg["G"]:
            hasil = "Ganti pasangan. Tujuan: %s (An = A')." % (
                "-" if sg["tujuan"] is None else NAMA_FASE[sg["tujuan"]])
        else:
            hasil = "Tahan hijau %s." % NAMA_FASE[sim.fase]
    else:
        hasil = "G diabaikan (kuning / merah semua)."
    return (
        "Pasangan : %s %s\n"
        "A S1 S0  : %d  %d  %d\n"
        "D0..D1   : %d %d  (K+P di U-S, T-B)\n"
        "E0..E1   : %d %d  (ambulans di pasangan)\n"
        "Ec=%d Eo=%d Do=%d T=%d  (%.1f / %d s)\n"
        "%s\n%s\n=> %s\n"
        "H0, H1   : %d %d   H0 . H1 = 0\n"
        "Pelanggaran interlock: %d" % (
            nama_sub, NAMA_FASE[sim.fase], a, s1, s0,
            sg["D"][0], sg["D"][1], sg["E"][0], sg["E"][1],
            sg["Ec"], sg["Eo"], sg["Do"], sg["T"], sim.t_keadaan, sg["tmin"],
            pers, sub, hasil, h[0], h[1], sim.pelanggaran))


def teks_panel_statistik(sim):
    rt = sim.rata_tunggu
    q = sim.antrean()
    lg = sim.lewat_gerak
    return (
        "Waktu simulasi    : %s\n"
        "Kendaraan lewat   : %d  (lurus %d / kiri %d / kanan %d)\n"
        "Rata-rata menunggu: %s\n"
        "Siklus fase 0     : %d\n"
        "Antrean U/S/T/B   : %d / %d / %d / %d\n"
        "Tumpang tindih    : %d" % (
            fmt_waktu(sim.t), sim.lewat, lg["S"], lg["L"], lg["R"],
            "-" if rt is None else "%.1f s" % rt, sim.siklus,
            q[0], q[1], q[2], q[3], sim.tabrakan))


# --------------------------------------------------------------------------
# 6. Penggambaran (satu kode gambar, dua kuas: tkinter dan Pillow)
# --------------------------------------------------------------------------

WARNA = dict(
    ground="#d8e1dd", jalan="#3a4442", marka="#e8eeec", pemisah="#8a9694",
    label="#33423f", tepi="#2b3331", sensor_kosong="#444f4d", sensor_isi="#4f8a85",
    hijau="#1d9a58", kuning="#d79b00", merah="#d0402f", mati="#7b8a88",
    rumah="#161e1d", kaca="#1c2a2e", biru="#3b8cf2",
)


def titik(a, s, z):
    """Koordinat dunia: s sepanjang arah masuk, z ke sisi kiri pengemudi."""
    lx, ly = a.kiri
    return (a.ox + a.dx * s + lx * z, a.oy + a.dy * s + ly * z)


def kotak(a, s0, s1, z0, z1):
    return [titik(a, s0, z0), titik(a, s1, z0), titik(a, s1, z1), titik(a, s0, z1)]


def _gambar_mobil(k, c, kedip):
    P = WARNA
    f = c.jalur.pos(c.s)
    r = c.jalur.pos(c.s - c.panjang)
    dx, dy = f[0] - r[0], f[1] - r[1]
    n = math.hypot(dx, dy) or 1.0
    ux, uy = dx / n, dy / n
    px, py = -uy, ux

    def kot(f0, f1, z0, z1):
        return [(r[0] + ux * n * fa + px * z, r[1] + uy * n * fa + py * z)
                for fa, z in ((f0, z0), (f1, z0), (f1, z1), (f0, z1))]

    hw = c.lebar / 2
    k.poligon(kot(0, 1, -hw, hw), c.warna, P["tepi"])
    if c.truk:
        k.poligon(kot(1 - 11 / c.panjang, 1, -hw, hw), "#5e6a75")
    k.poligon(kot(0.58, 0.76, -hw + 2.5, hw - 2.5), P["kaca"])
    if c.darurat:
        k.poligon(kot(0, 1, -1.5, 1.5), P["merah"])
        k.poligon(kot(0.40, 0.52, -5, -1.5), "#e5372a" if kedip else "#2d6df0")
        k.poligon(kot(0.40, 0.52, 1.5, 5), "#2d6df0" if kedip else "#e5372a")
    if c.rem:
        w = 2.0 / c.panjang
        k.poligon(kot(0, w, -hw + 1.5, -hw + 4.5), "#ff3b2f")
        k.poligon(kot(0, w, hw - 4.5, hw - 1.5), "#ff3b2f")


def gambar_dunia(k, sim, kedip):
    """Gambar seluruh persimpangan lewat kuas k.
    kedip: True/False bergantian untuk lampu strobo ambulans."""
    P = WARNA
    k.mulai()
    k.poligon([(0, 0), (W, 0), (W, H), (0, H)], P["ground"])
    k.poligon([(C - ROAD, 0), (C + ROAD, 0), (C + ROAD, H), (C - ROAD, H)], P["jalan"])
    k.poligon([(0, C - ROAD), (W, C - ROAD), (W, C + ROAD), (0, C + ROAD)], P["jalan"])
    for pts in ([(C - ROAD, 0), (C - ROAD, C - ROAD), (0, C - ROAD)],
                [(C + ROAD, 0), (C + ROAD, C - ROAD), (W, C - ROAD)],
                [(C - ROAD, H), (C - ROAD, C + ROAD), (0, C + ROAD)],
                [(C + ROAD, H), (C + ROAD, C + ROAD), (W, C + ROAD)]):
        k.garis(pts, P["tepi"], 2)
    for p0, p1 in (((C, 0), (C, C - ROAD - 2)), ((C, C + ROAD + 2), (C, H)),
                   ((0, C), (C - ROAD - 2, C)), ((C + ROAD + 2, C), (W, C))):
        k.garis([p0, p1], P["marka"], 2, putus=(14, 10))

    lamp = sim.lampu()
    for i, a in enumerate(ARAH):
        # pemisah lajur
        k.garis([titik(a, 0, (Q_R + Q_T) / 2), titik(a, STOP_S - 4, (Q_R + Q_T) / 2)],
                P["pemisah"], 1, putus=(8, 8))
        # sensor antrean tiap lajur
        for lajur, q in ((0, Q_T), (1, Q_R)):
            terisi = any(STOP_S - DET <= c.s < STOP_S for c in sim.mobil[i][lajur])
            k.poligon(kotak(a, STOP_S - DET, STOP_S, q - 10, q + 10),
                      P["sensor_isi"] if terisi else P["sensor_kosong"])
        # panah belok kanan di lajur tengah
        s_pan = STOP_S - 40
        k.garis([titik(a, s_pan - 18, Q_R), titik(a, s_pan, Q_R), titik(a, s_pan, Q_R - 7)],
                P["marka"], 2)
        k.poligon([titik(a, s_pan - 4, Q_R - 7), titik(a, s_pan + 4, Q_R - 7),
                   titik(a, s_pan, Q_R - 13)], P["marka"])
        # zebra cross dan garis henti
        z = 3
        while z < ROAD - 3:
            k.poligon(kotak(a, STOP_S + 7, STOP_S + 17, z, z + 4.5), P["marka"])
            z += 8
        k.poligon(kotak(a, STOP_S, STOP_S + 3, 0, ROAD), P["marka"])
        for lajur in sim.mobil[i]:
            for c in lajur:
                _gambar_mobil(k, c, kedip)

    # satu kepala lampu per kaki; kedua kaki satu pasangan menyala sama
    for i, a in enumerate(ARAH):
        x, y = titik(a, STOP_S - 26, ROAD + 14)
        nyala = (lamp["M%d" % a.sumbu], lamp["K%d" % a.sumbu], lamp["H%d" % a.sumbu])
        k.poligon([(x - 8, y - 22), (x + 8, y - 22), (x + 8, y + 22), (x - 8, y + 22)],
                  P["rumah"], "#3a4846")
        for on, warna, dy in zip(nyala, (P["merah"], P["kuning"], P["hijau"]), (-14, 0, 14)):
            k.lingkaran(x, y + dy, 5.2, warna if on else P["mati"])
        if sim.pejalan[a.sumbu]:
            k.lingkaran(x, y - 31, 4, P["biru"])

    q = sim.antrean()
    k.teks(C - ROAD - 10, 20, "UTARA - %d" % q[0], P["label"], "e")
    k.teks(C + ROAD + 10, H - 20, "SELATAN - %d" % q[1], P["label"], "w")
    k.teks(W - 10, C - ROAD - 14, "TIMUR - %d" % q[2], P["label"], "e")
    k.teks(10, C + ROAD + 14, "BARAT - %d" % q[3], P["label"], "w")


class KuasTk:
    """Kuas untuk tkinter.Canvas."""
    def __init__(self, kanvas):
        self.cv = kanvas

    def mulai(self):
        self.cv.delete("all")

    def poligon(self, pts, isi, garis=""):
        datar = [v for p in pts for v in p]
        self.cv.create_polygon(*datar, fill=isi, outline=garis)

    def garis(self, pts, warna, lebar=2, putus=None):
        datar = [v for p in pts for v in p]
        opsi = dict(fill=warna, width=lebar)
        if putus:
            opsi["dash"] = putus
        self.cv.create_line(*datar, **opsi)

    def lingkaran(self, x, y, r, isi):
        self.cv.create_oval(x - r, y - r, x + r, y + r, fill=isi, outline="")

    def teks(self, x, y, s, warna, jangkar="center"):
        self.cv.create_text(x, y, text=s, fill=warna, anchor=jangkar,
                            font=("TkDefaultFont", 9, "bold"))


class KuasPillow:
    """Kuas untuk Pillow, dipakai untuk menyimpan gambar PNG."""
    def __init__(self, skala=2):
        from PIL import Image, ImageDraw, ImageFont
        self._Image = Image
        self.sk = skala
        self.img = Image.new("RGB", (W * skala, H * skala), "white")
        self.d = ImageDraw.Draw(self.img)
        try:
            self.font = ImageFont.load_default(size=11 * skala)
        except TypeError:           # Pillow lama
            self.font = ImageFont.load_default()

    def mulai(self):
        pass

    def _s(self, pts):
        return [(x * self.sk, y * self.sk) for x, y in pts]

    def poligon(self, pts, isi, garis=""):
        self.d.polygon(self._s(pts), fill=isi, outline=garis or None)

    def garis(self, pts, warna, lebar=2, putus=None):
        pts = self._s(pts)
        if not putus or len(pts) != 2:
            self.d.line(pts, fill=warna, width=int(lebar * self.sk), joint="curve")
            return
        (x0, y0), (x1, y1) = pts
        panjang = math.hypot(x1 - x0, y1 - y0)
        if panjang == 0:
            return
        ux, uy = (x1 - x0) / panjang, (y1 - y0) / panjang
        pos, tebal, jeda = 0.0, putus[0] * self.sk, putus[1] * self.sk
        while pos < panjang:
            akhir = min(pos + tebal, panjang)
            self.d.line([(x0 + ux * pos, y0 + uy * pos),
                         (x0 + ux * akhir, y0 + uy * akhir)],
                        fill=warna, width=int(lebar * self.sk))
            pos += tebal + jeda

    def lingkaran(self, x, y, r, isi):
        s = self.sk
        self.d.ellipse([(x - r) * s, (y - r) * s, (x + r) * s, (y + r) * s], fill=isi)

    def teks(self, x, y, s, warna, jangkar="center"):
        anc = {"e": "rm", "w": "lm", "center": "mm"}[jangkar]
        self.d.text((x * self.sk, y * self.sk), s, fill=warna, font=self.font, anchor=anc)

    def simpan(self, berkas):
        self.img.resize((W, H), self._Image.LANCZOS).save(berkas)


# --------------------------------------------------------------------------
# 7. Jendela interaktif (tkinter)
# --------------------------------------------------------------------------

def jalankan_gui(sim):
    import tkinter as tk

    BG = "#edf1f0"
    root = tk.Tk()
    root.title("Simpang Empat Boolean")
    root.configure(bg=BG)

    status = {"jalan": True, "acc": 0.0, "ui": 1.0}
    kec = tk.IntVar(value=1)
    mode = tk.StringVar(value="adaptif")
    gerak_amb = tk.StringVar(value="S")

    # ---------- kolom kiri: kontrol + kanvas ----------
    kiri = tk.Frame(root, bg=BG)
    kiri.grid(row=0, column=0, padx=(12, 6), pady=10, sticky="n")
    bar = tk.Frame(kiri, bg=BG)
    bar.pack(fill="x", pady=(0, 8))

    def ganti_jalan():
        status["jalan"] = not status["jalan"]
        tombol_jalan.config(text="Jeda" if status["jalan"] else "Lanjut")

    def ulangi():
        sim.reset()
        perbarui_panel()

    tombol_jalan = tk.Button(bar, text="Jeda", width=7, command=ganti_jalan)
    tombol_jalan.pack(side="left")
    tk.Button(bar, text="Ulangi", width=7, command=ulangi).pack(side="left", padx=(6, 12))
    for v in (1, 2, 4):
        tk.Radiobutton(bar, text="%dx" % v, variable=kec, value=v,
                       indicatoron=False, width=4, bg=BG).pack(side="left")

    def ganti_mode():
        sim.mode = mode.get()
        sim.reset_statistik()
        sim.catat("Mode %s. Statistik diulang." % ("adaptif" if sim.mode == "adaptif" else "timer tetap"))

    tk.Label(bar, text="  ", bg=BG).pack(side="left")
    tk.Radiobutton(bar, text="Adaptif", variable=mode, value="adaptif",
                   indicatoron=False, width=9, command=ganti_mode, bg=BG).pack(side="left")
    tk.Radiobutton(bar, text="Timer tetap", variable=mode, value="tetap",
                   indicatoron=False, width=11, command=ganti_mode, bg=BG).pack(side="left")

    kanvas = tk.Canvas(kiri, width=W, height=H, highlightthickness=0)
    kanvas.pack()
    kuas = KuasTk(kanvas)

    # ---------- kolom kanan ----------
    kanan = tk.Frame(root, bg=BG)
    kanan.grid(row=0, column=1, padx=(6, 12), pady=10, sticky="n")

    skala_ui = {}

    def baris_skala(induk, kunci, teks, dari, ke, nilai, aksi, satuan=""):
        f = tk.Frame(induk, bg=BG)
        f.pack(fill="x", padx=6)
        tk.Label(f, text=teks, width=14, anchor="w", bg=BG).pack(side="left")
        lbl = tk.Label(f, width=8, anchor="e", bg=BG)

        def beri(v):
            n = int(float(v))
            aksi(n)
            lbl.config(text="%d%s" % (n, satuan))

        sk = tk.Scale(f, from_=dari, to=ke, orient="horizontal", showvalue=False,
                      length=230, width=12, bg=BG, highlightthickness=0, command=beri)
        sk.set(nilai)
        sk.pack(side="left")
        lbl.pack(side="left")
        skala_ui[kunci] = sk

    f_arus = tk.LabelFrame(kanan, text=" Arus dan arah belok ", bg=BG)
    f_arus.pack(fill="x")
    for i, a in enumerate(ARAH):
        baris_skala(f_arus, "laju%d" % i, a.nama, 0, 30, sim.laju[i],
                    lambda n, i=i: sim.laju.__setitem__(i, n), "/mnt")
    baris_skala(f_arus, "kanan", "Belok kanan", 0, 60, sim.pct_kanan,
                lambda n: setattr(sim, "pct_kanan", n), " %")
    baris_skala(f_arus, "kiri", "Belok kiri", 0, 40, sim.pct_kiri,
                lambda n: setattr(sim, "pct_kiri", n), " %")
    baris_skala(f_arus, "tmin", "Hijau minimum", 4, 25, sim.tmin,
                lambda n: setattr(sim, "tmin", n), " s")
    f_pre = tk.Frame(f_arus, bg=BG)
    f_pre.pack(fill="x", padx=6, pady=3)

    def terapkan_preset(p):
        laju, kn, kr = p
        for i in range(4):
            skala_ui["laju%d" % i].set(laju[i])
        skala_ui["kanan"].set(kn)
        skala_ui["kiri"].set(kr)

    for nama, p in PRESET.items():
        tk.Button(f_pre, text=nama, command=lambda p=p: terapkan_preset(p)).pack(side="left", padx=2)

    f_kej = tk.LabelFrame(kanan, text=" Kejadian ", bg=BG)
    f_kej.pack(fill="x", pady=(6, 0))
    b0 = tk.Frame(f_kej, bg=BG)
    b0.pack(fill="x", padx=6, pady=1)
    tk.Label(b0, text="Ambulans akan:", bg=BG, width=15, anchor="w").pack(side="left")
    for teks, v in (("Lurus", "S"), ("Belok kiri", "L"), ("Belok kanan", "R")):
        tk.Radiobutton(b0, text=teks, variable=gerak_amb, value=v, bg=BG).pack(side="left")
    b1 = tk.Frame(f_kej, bg=BG)
    b1.pack(fill="x", padx=6, pady=1)
    tk.Label(b1, text="Datang dari:", bg=BG, width=15, anchor="w").pack(side="left")
    tombol_amb = []
    for i, a in enumerate(ARAH):
        t = tk.Button(b1, text=a.nama, command=lambda i=i: sim.kirim_ambulans(i, gerak_amb.get()))
        t.pack(side="left", padx=2)
        tombol_amb.append(t)
    b2 = tk.Frame(f_kej, bg=BG)
    b2.pack(fill="x", padx=6, pady=1)
    tk.Label(b2, text="Penyeberang di:", bg=BG, width=15, anchor="w").pack(side="left")
    tombol_ped = []
    for s in range(2):
        t = tk.Button(b2, text=NAMA_FASE[s], width=6,
                      command=lambda s=s: (sim.tekan_penyeberang(s), perbarui_panel()))
        t.pack(side="left", padx=2)
        tombol_ped.append(t)

    f_logika = tk.LabelFrame(kanan, text=" Logika Boolean langsung ", bg=BG)
    f_logika.pack(fill="x", pady=(6, 0))
    teks_logika = tk.StringVar()
    tk.Label(f_logika, textvariable=teks_logika, justify="left", anchor="w",
             font=("Courier", 9), bg=BG).pack(fill="x", padx=6, pady=2)

    f_stat = tk.LabelFrame(kanan, text=" Statistik ", bg=BG)
    f_stat.pack(fill="x", pady=(6, 0))
    teks_stat = tk.StringVar()
    tk.Label(f_stat, textvariable=teks_stat, justify="left", anchor="w",
             font=("Courier", 9), bg=BG).pack(fill="x", padx=6, pady=2)

    f_log = tk.LabelFrame(kanan, text=" Log keputusan ", bg=BG)
    f_log.pack(fill="x", pady=(6, 0))
    kotak_log = tk.Text(f_log, height=5, width=64, state="disabled",
                        font=("Courier", 9), bg="#f8faf9", relief="flat")
    kotak_log.pack(padx=6, pady=2)

    def perbarui_panel():
        teks_logika.set(teks_panel_logika(sim))
        teks_stat.set(teks_panel_statistik(sim))
        for arah, t in enumerate(tombol_ped):
            hijau = (sim.fase == arah and sim.sub == "H")
            t.config(state="disabled" if hijau else "normal",
                     relief="sunken" if sim.pejalan[arah] else "raised")
        for i, t in enumerate(tombol_amb):
            t.config(state="disabled" if sim.ambulans_menunggu[i] else "normal")
        if sim.log_kotor:
            kotak_log.config(state="normal")
            kotak_log.delete("1.0", "end")
            for waktu, pesan in sim.log[:5]:
                kotak_log.insert("end", "%s  %s\n" % (fmt_waktu(waktu), pesan))
            kotak_log.config(state="disabled")
            sim.log_kotor = False

    terakhir = [time.perf_counter()]

    def putaran():
        sekarang = time.perf_counter()
        dt = min(0.1, sekarang - terakhir[0])
        terakhir[0] = sekarang
        if status["jalan"]:
            status["acc"] += dt * kec.get()
            n = 0
            while status["acc"] >= DT and n < 60:
                sim.langkah(DT)
                status["acc"] -= DT
                n += 1
            if n >= 60:
                status["acc"] = 0.0
        gambar_dunia(kuas, sim, int(sekarang * 1000 / 160) % 2 == 0)
        status["ui"] += dt
        if status["ui"] > 0.1 or sim.log_kotor:
            perbarui_panel()
            status["ui"] = 0.0
        root.after(16, putaran)

    root.bind("<space>", lambda e: ganti_jalan())
    perbarui_panel()
    putaran()
    root.mainloop()


# --------------------------------------------------------------------------
# 8. Uji otomatis (tanpa tampilan)
# --------------------------------------------------------------------------

def _siapkan_nol(seed, mode="adaptif"):
    sim = Simulasi(seed=seed)
    sim.mode = mode
    sim.laju = [0, 0, 0, 0]
    sim.reset()
    sim.fase, sim.sub, sim.t_keadaan = 0, "H", 0.0     # T = 0 di awal fase 0
    return sim


def _jalankan(sim, detik):
    for _ in range(int(detik * 60)):
        sim.langkah(DT)


def uji():
    gagal = 0

    def cek(nama, ok, info=""):
        nonlocal gagal
        print("[%s] %s %s" % ("LULUS" if ok else "GAGAL", nama, info))
        gagal += (not ok)

    # 1. Penyederhanaan lama tetap berlaku
    ok = all(g_awal(k, p, t) == g_sederhana(k, p, t) for k, p, t in product((0, 1), repeat=3))
    cek("G = T(K + P) setara bentuk kanonik K'PT + KP'T + KPT", ok)

    # 2. Pasangan tujuan selalu pasangan lain (An = A')
    cek("Pasangan tujuan An = A' (selalu pasangan lain)",
        all(tujuan_boolean(c) == 1 - c and tujuan_boolean(c) != c for c in (0, 1)))

    # 3. Interlock aljabar: untuk semua 8 kode, paling banyak satu hijau
    ok = True
    for a, s1, s0 in product((0, 1), repeat=3):
        lp = lampu_dari_kode(a, s1, s0)
        if lp["H0"] and lp["H1"]:
            ok = False
        if lp["H0"] + lp["K0"] + lp["H1"] + lp["K1"] > 1:
            ok = False
    cek("Interlock H0 . H1 = 0 untuk semua kode A S1 S0", ok)

    # 4. Simulasi panjang: tanpa pelanggaran, tanpa tabrakan, semua gerakan terlayani
    skenario = [("Normal", *PRESET["Normal"]), ("Padat", *PRESET["Padat"]),
                ("Banyak kanan", *PRESET["Banyak kanan"])]
    ringkas = {}
    for nama, laju, kn, kr in skenario:
        for mode in ("adaptif", "tetap"):
            sim = Simulasi(seed=11)
            sim.mode = mode
            sim.laju = list(laju)
            sim.pct_kanan, sim.pct_kiri = kn, kr
            sim.reset()
            _jalankan(sim, 900)
            lg = sim.lewat_gerak
            ok = (sim.pelanggaran == 0 and sim.tabrakan == 0
                  and lg["S"] > 0 and lg["L"] > 0 and lg["R"] > 0)
            ringkas[(nama, mode)] = (sim.rata_tunggu or 0, sim.lewat)
            cek("15 menit, %s, mode %s" % (nama, mode), ok,
                "(lurus %d, kiri %d, kanan %d | pelanggaran %d, tumpang tindih %d | menunggu %.1f s)" % (
                    lg["S"], lg["L"], lg["R"], sim.pelanggaran, sim.tabrakan, sim.rata_tunggu or 0))

    # 5. Ambulans: tiga jenis gerakan saat T = 0
    kasus = [("lurus dari Timur", 2, "S", 1), ("belok kanan dari Timur", 2, "R", 1),
             ("belok kiri dari Barat", 3, "L", 1), ("belok kanan dari Barat", 3, "R", 1)]
    for nama, arah, gerak, fase_harap in kasus:
        sim = _siapkan_nol(21)
        sim.kirim_ambulans(arah, gerak)
        sim.langkah(DT)
        t0 = sim.t
        reaksi = None
        for _ in range(60 * 10):
            sim.langkah(DT)
            if sim.sub == "K":
                reaksi = sim.t - t0
                break
        target = sim.target
        _jalankan(sim, 6)
        ok = (reaksi is not None and reaksi < 1.0 and target == fase_harap
              and sim.fase == fase_harap and sim.sub == "H")
        cek("Ambulans %s memberi hijau ke %s" % (nama, NAMA_FASE[fase_harap]), ok,
            "(reaksi %.2f s, fase kini %d %s)" % (reaksi if reaksi is not None else -1, sim.fase, sim.sub))

    # 6. Ec menahan hijau walau ada ambulans lain di sumbu merah
    sim = _siapkan_nol(31)
    sim.kirim_ambulans(0, "S")      # Utara (pasangan U-S sedang hijau)
    sim.kirim_ambulans(2, "S")      # Timur (pasangan T-B)
    _jalankan(sim, 0.1)
    cek("Ec=1 menahan hijau walau ada ambulans di pasangan lain",
        sim.sinyal["Ec"] == 1 and sim.sinyal["Eo"] == 1 and sim.sinyal["G"] == 0
        and sim.fase == 0 and sim.sub == "H")

    # 6b. Belok kanan mengalah pada arus lurus lawan, tanpa tumpang tindih
    sim = _siapkan_nol(41)
    sim._coba_munculkan(0, "R", False)       # Utara belok kanan
    sim._coba_munculkan(1, "S", False)       # Selatan lurus, datang bersamaan
    _jalankan(sim, 25)
    cek("Belok kanan menunggu celah dari arus lurus lawan",
        sim.tabrakan == 0 and sim.lewat == 2,
        "(lewat %d, tumpang tindih %d)" % (sim.lewat, sim.tabrakan))

    # 7. Belok benar-benar terjadi pada jalur melengkung
    j = JALUR[(0, "R")]
    xa, ya = j.pos(j.s_belok1 - 1)
    xb, yb = j.pos(j.s_belok1 + 40)
    cek("Jalur belok kanan Utara berakhir menghadap Barat (x menurun)", xb < xa and abs(yb - ya) < 2)

    print("\nPerbandingan rata-rata menunggu (detik), 15 menit:")
    for nama, *_ in skenario:
        a, t = ringkas[(nama, "adaptif")], ringkas[(nama, "tetap")]
        print("  %-14s adaptif %.1f (lewat %d) | tetap %.1f (lewat %d)" % (nama, a[0], a[1], t[0], t[1]))
    print("\nSemua uji lulus." if not gagal else "\n%d uji gagal." % gagal)
    return 1 if gagal else 0


# --------------------------------------------------------------------------
# 9. Titik masuk
# --------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser(description="Simulasi persimpangan empat arah (dua pasang) dengan belok dan logika Boolean.")
    ap.add_argument("--uji", action="store_true", help="jalankan uji otomatis lalu keluar")
    ap.add_argument("--gambar", metavar="BERKAS.png", help="simpan gambar persimpangan (butuh Pillow)")
    ap.add_argument("--detik", type=float, default=40.0, help="lama simulasi sebelum gambar disimpan")
    ap.add_argument("--seed", type=int, default=None, help="biji acak agar hasil bisa diulang")
    args = ap.parse_args()

    if args.uji:
        sys.exit(uji())

    sim = Simulasi(seed=args.seed)
    if args.gambar:
        for _ in range(int(args.detik * 60)):
            sim.langkah(DT)
        kuas = KuasPillow()
        gambar_dunia(kuas, sim, True)
        kuas.simpan(args.gambar)
        print("Gambar disimpan di", args.gambar)
        return

    try:
        jalankan_gui(sim)
    except ImportError:
        print("tkinter tidak terpasang. Di Linux: sudo apt install python3-tk\n"
              "Sementara itu, uji otomatis dijalankan:\n")
        sys.exit(uji())


if __name__ == "__main__":
    main()
