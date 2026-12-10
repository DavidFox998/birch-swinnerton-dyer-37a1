#!/usr/bin/env python3
"""B2-37 verdict: certified Pi_37 closure for 37a1.
L hull from the two AFE settings (stageB2 results, each +- (tail+ttail));
F_37 = deg * area / ((2 pi)^2 kappa_37 L), deg phi = 2 (MEASURED in
Build B), area = Omega^2 * Im(tau), Omega = Build C certified interval
(width exactly 1e-38), kappa_37 = 37/(8 pi^3), Im(tau) = j-solve value
0.8189153991061464451624... in the orientation area = Omega^2 Im(tau)
(|Im(w1/w0)|, PARI periods agree; the S-dual branch 1.2211273... has
the same j and is NOT the area branch)."""
import json
from fractions import Fraction
from mpmath import mp, mpf, pi, iv

mp.dps = 80
B = '/home/hatch/workspace/bsd-consolidation/jump-37a1/b2'
rA = json.load(open(f'{B}/stageB2_result_B2A.json'))
rB = json.load(open(f'{B}/stageB2_result_B2B.json'))
print("B2A:", rA)
print("B2B:", rB)

def hull(r):
    L = mp.mpf(r['L'].split()[0].strip('()')) if 'j' in r['L'] else mp.mpf(r['L'])
    b = mp.mpf(r['tail_bound']) + mp.mpf(r['ttail_bound'])
    return (L - b, L + b)
hA, hB = hull(rA), hull(rB)
lo = max(hA[0], hB[0]); hi = min(hA[1], hB[1])
print("hull A width:", mp.nstr(hA[1] - hA[0], 3), " hull B width:", mp.nstr(hB[1] - hB[0], 3))
print("L intersection: [", mp.nstr(lo, 40), ",", mp.nstr(hi, 40), "] width", mp.nstr(hi - lo, 3))
mid = (lo + hi) / 2
print("L mid vs PARI 2.492262044273650774: diff", mp.nstr(abs(mid - mp.mpf('2.492262044273650774')), 3))

d = json.load(open('/home/hatch/workspace/bsd-consolidation/jump-37a1/omega37/omega_cert_data_37a1.json'))
om_lo = Fraction(d['om_lo']); om_hi = Fraction(d['om_hi'])
def dec(fr):
    return mp.nstr(mp.mpf(fr.numerator) / mp.mpf(fr.denominator), 50, strip_zeros=False)
iv.dps = 80
Om = iv.mpf([dec(om_lo), dec(om_hi)])
ImT = iv.mpf('0.818915399106146445162493280838634642551471110647786798673908')
Liv = iv.mpf([mp.nstr(lo, 50), mp.nstr(hi, 50)])
kap = iv.mpf(37) / (8 * iv.pi ** 3)
area = Om ** 2 * ImT
F = 2 * area / ((2 * iv.pi) ** 2 * kap * Liv)
print("area in", area)
print("F_37 in", F, " width", mp.nstr(mp.mpf(F.b) - mp.mpf(F.a), 3))
print("1 in F:", F.a <= 1 <= F.b)
P = 2 * area / (4 * iv.pi ** 2)
print("<f,f> route-1 (deg*area/(4 pi^2)) in", P)
print("<f,f> route-2 (kappa * L)          in", kap * Liv)
