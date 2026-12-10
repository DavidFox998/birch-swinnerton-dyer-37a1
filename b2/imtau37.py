#!/usr/bin/env python3
"""Im(tau) for 37a1 by two independent routes at ~100 digits.
Route A: PARI ellperiods at real_precision 100, tau = w1/w2.
Route B: solve j(i t) = c4^3/Delta = 110592/37 exactly (j > 1728,
so tau is on the imaginary axis, q = exp(-2 pi t) > 0), via the
q-expansion j = E4^3 / Delta_q. Cross-check: Omega^2 * Im(tau)
against Build B's PARI area 7.338132740789576739 (anchor)."""
import sys
sys.path.insert(0, '/home/hatch/workspace/bsd-consolidation/descent2/venv/lib/python3.12/site-packages')
from cypari2 import Pari
pari = Pari(); pari.allocatemem(512 * 1024 * 1024)
pari.set_real_precision(100)
E = pari.ellinit([0, 0, 1, -1, 0])
w = pari.ellperiods(E)
# 37a1 basis: w[0] = Omega (real), w[1] = -2.451389381986790061*I.
# The verdict consumes Im(tau) in the orientation area = Omega^2 *
# Im(tau), i.e. |Im(w[1]/w[0])| = 0.8189153991061464452... — NOT
# Im(w[0]/w[1]) = 1.2211273... (the S-dual ratio; same j, wrong
# branch for the area — j alone cannot distinguish tau from -1/tau).
tau = w[1] / w[0]
imA = abs(float(tau.imag()))
areaA = abs((w[0].conj() * w[1]).imag())
print("Route A (PARI)     Im(tau) = |Im(w1/w0)| =", str(abs(tau.imag()))[:65])
print("Route A (PARI)     area = |Im(conj(w0) w1)| =", str(areaA)[:30])

from mpmath import mp, mpf, pi, exp, findroot
mp.dps = 100
jtar = mpf(110592) / mpf(37)
def j_of_t(t):
    q = exp(-2 * pi * t)
    sig = mpf(0)
    qn = q
    for n in range(1, 120):
        d3 = sum(d ** 3 for d in range(1, n + 1) if n % d == 0)
        sig += d3 * qn
        qn *= q
        if abs(qn) < mpf(10) ** (-110):
            break
    E4 = 1 + 240 * sig
    pr = mpf(1)
    qn = q
    for n in range(1, 120):
        pr *= (1 - qn) ** 24
        qn *= q
        if abs(qn) < mpf(10) ** (-110):
            break
    Dq = q * pr
    return E4 ** 3 / Dq
tB = findroot(lambda t: j_of_t(t) - jtar, mpf('0.8189153991061464452'))
print("Route B (j-solve)  Im(tau) =", mp.nstr(tB, 60))
Om = mpf('2.993458646231959629832009979452508177795')
print("area check: Omega^2 * Im(tau_B) =", mp.nstr(Om ** 2 * tB, 20), " vs Build B PARI area 7.338132740789576739")
print("IMTAU37 =", mp.nstr(tB, 60))
