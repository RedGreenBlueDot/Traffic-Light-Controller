# Pengendali lalu lintas

# Rangkaian Boolean
def g_sederhana(k, p, t):          # G = T(K + P)
    return int(t and (k or p))

def g_adaptif(ec, eo, t, do):      # G = Ec' (Eo + T Do)
    return int(not ec and (eo or (t and do)))

def g_tetap(t):                    # G = T
    return int(t)

def lampu(a, s1, s0):              # keluaran lampu pasangan 0 (U-S) dan 1 (T-B)
    out = {}
    for p in (0, 1):
        cocok = (a == p)
        h = cocok and not s1 and not s0      # hijau  = A S1' S0'
        k = cocok and not s1 and s0          # kuning = A S1' S0
        out[p] = (h, k, not (h or k))        # merah  = (H + K)'
    return out