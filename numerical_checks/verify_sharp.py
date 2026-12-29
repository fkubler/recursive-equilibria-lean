"""Floating-point checks for Theorem 4 (sharpness; Section 6.3) and its proof (Appendix B.4). No proof uses these numbers.
For several gamma: build the primitives of the proof with small positive eta and eps, solve both branch markets from many random starts,
and check that each has exactly one solution, with slack floors at b_i, and that consumption at the repeated shock differs.
Also: random tests of the derivative formula for H_T and of the inequality behind the weak form of condition (10).
Run:  python3 verify_sharp.py      Needs NumPy and SciPy."""
import sys, time, warnings
import numpy as np
from scipy.optimize import brentq, root
warnings.filterwarnings("ignore"); T0 = time.time(); bad = []; rng = np.random.default_rng(1)
def ok(name, cond, info=''):
    print(('PASS ' if cond else 'FAIL ') + name + (f'   [{info}]' if info != '' else '')); cond or bad.append(name)

def build(g, r, cl=1e-2, T=400., eta=1e-4, eps=1e-7):
    f = .5 * (1 - r); b = lambda y: y**(g-1) / (1 + y**(g-1)); t = lambda y: y * b(y); H = lambda y, d: y * (1 + d - b(y)) / (1 - t(y) / T)
    N = lambda u, d: d * (1+u)**2 + 1 - (g-2) * u + (1+d) * (g-1) * u**(1 + 1/(g-1)) / T
    uu = np.exp(np.linspace(-8, 8, 200001)); dT = brentq(lambda d: N(uu, d).min(), 0, (g-2)**2 / (4*(g-1))); d = dT * (1 - cl)
    j = np.argmin(N(uu, d)); y1, y2 = [brentq(lambda u: N(u, d), p, q)**(1/(g-1)) for p, q in ((1e-9, uu[j]), (uu[j], 1e6))]
    K = (H(y1, d) + H(y2, d)) / 2; ym = brentq(lambda y: t(y) - T, 1, 2*T) * (1 - 1e-9)
    L, M, U = brentq(lambda y: H(y, d) - K, 1e-9, y1), brentq(lambda y: H(y, d) - K, y1, y2), brentq(lambda y: H(y, d) - K, y2, ym)
    D = t(2*U - M); x0 = lambda y: 1 / (1 - t(y)/T)
    A0 = lambda y: f * x0(y)**g * (D - t(y)); C0 = lambda y: x0(y)**g * (d * y**g + t(y)) + (1-f) * T * x0(y)**(g-1)
    G = [(C0(M) + C0(U)) / 2, (A0(M) + A0(L)) / 2]; db = 2 * (1-2/g)**2 / (1 - (1-2/g)**2) + .1; J = [(1 + db) * q**(1/g) / 2 for q in G]
    Rb = [[J[0], J[0], 0], [0, J[1], J[1]]]; eb = [[0, 0, 1], [1, 0, 0]]
    mk = lambda i: (np.array([Rb[i], [0, eta, K], [f*T, eta, (1-f)*T]], float), np.array([eb[i], [0, 1, 0], [f*(T-D), 0, 0]], float), np.array([db, d, (1-f)*T + f*D]))
    out = []
    for i in (0, 1):
        R, e, dd = mk(i); R = np.where(R == 0, eps, R); e = np.where(e == 0, eps, e); out.append((R, e, dd))
    return out, (L, M, U), d, b

def demand(lp, R, e, g):
    """Exact demand on the chain b -> s-hat -> s-bar: factors z only rise, and only where wealth is zero (backward recursion)."""
    p = np.exp(lp); x = np.exp(lp / g); c = np.empty((3, 3)); W = np.empty((3, 3)); Z = np.empty((3, 3))
    for h in range(3):
        k = R[:, h] * p / x; E = p * e[:, h]                         # expenditure at node s with factor z is k_s z
        z3 = E[2] / k[2]                                            # threshold factor at the last node
        W3 = lambda z: max(k[2] * z - E[2], 0.)
        def thr(k0, E0, nxt, knots):                                # zero of k0 z - E0 + nxt(z), increasing and piecewise linear
            lo, hi = 0., E0 / k0
            for q in sorted(knots):
                if lo < q < hi:
                    if k0 * q - E0 + nxt(q) < 0: lo = q
                    else: hi = q
            flo, fhi = k0 * lo - E0 + nxt(lo), k0 * hi - E0 + nxt(hi)
            return lo - flo * (hi - lo) / (fhi - flo)
        z2 = thr(k[1], E[1], W3, [z3]); W2 = lambda z: max(k[1] * z - E[1] + W3(z), 0.)
        z1 = thr(k[0], E[0], W2, [z2, z3])
        a = max(1., z1); bb = max(a, z2); cc = max(bb, z3); Z[:, h] = a, bb, cc
        c[:, h] = R[:, h] * Z[:, h] / x; w = p * (c[:, h] - e[:, h]); W[:, h] = w.sum(), w[1:].sum(), w[2]
    return c, W, Z

def solve(R, e, d, g, n=300):
    om = e.sum(1) + d; S = []
    F = lambda lp: np.log(demand(lp, R, e, g)[0].sum(1) / om)
    centre = g * np.log((R * 1.0).max(1) / om)
    for k in range(n):
        s = root(F, centre + rng.uniform(-3, 6, 3) * (1 if k % 2 else .3), method='hybr', options=dict(xtol=1e-13, maxfev=400))
        if np.abs(F(s.x)).max() < 1e-9 and not any(np.abs(s.x - q).max() < 1e-5 for q in S): S.append(s.x)
    return S

for g, r in ((2.5, .03), (3., .1), (4., .2), (6., .4), (10., .6)):
    T = 4000. if g <= 3 else 400.
    mk, LMU, d, b = build(g, r, cl=1e-3, T=T)
    share = min((dd / (e.sum(1) + dd)).min() for R, e, dd in mk); info = [f'smallest pledgeable share {share:.4f}, bound {(1-2/g)**2:.4f}']; good = share > r
    cons = []
    for i, (R, e, dd) in enumerate(mk):
        S = solve(R, e, dd, g); good &= len(S) == 1
        c, W, Z = demand(S[0], R, e, g); y = np.exp((S[0][1] - S[0][2]) / g); cons.append(c[1])
        good &= W[0].min() > 0 and Z[0].max() == 1 and Z[1][1] > 1 and Z[1][0] == Z[1][2] == 1 and (Z[2] == Z[1]).all() and abs(y / LMU[2 if i == 0 else 0] - 1) < 1e-2
        info.append(f'branch {i+1}: {len(S)} solution, y={y:.4f}, c(s-hat)={np.round(c[1],4).tolist()}')
    ok(f'gamma={g}: one solution per branch, floors at b_i slack, different consumption', good and abs(cons[0] - cons[1]).max() > 1e-3, '; '.join(info))

# derivative of H_T
e1 = 0
for _ in range(2000):
    g = rng.uniform(2.05, 9); T = rng.uniform(20, 500); d = rng.uniform(0, 2); y = rng.uniform(.1, 5)
    b = lambda y: y**(g-1) / (1 + y**(g-1)); H = lambda y: y * (1 + d - b(y)) / (1 - y * b(y) / T); u = y**(g-1); h = 1e-5
    N = d * (1+u)**2 + 1 - (g-2) * u + (1+d) * (g-1) * u**(1 + 1/(g-1)) / T
    e1 = max(e1, abs((H(y+h) - H(y-h)) / (2*h) - N / ((1+u)**2 * (1 - y*b(y)/T)**2)))
ok('derivative of H_T', e1 < 1e-5, f'{e1:.1e}')

# sharper bound on a block
worst = np.inf
for _ in range(200000):
    n = rng.integers(1, 6); de = rng.uniform(.02, 1); q = (1 + de) / 2; et = rng.dirichlet(np.ones(n)); al = rng.dirichlet(np.ones(n)); K = (al / et).max(); v = rng.normal(size=n)
    if rng.random() < .5: v = 1 + rng.normal(size=n) * 10**rng.uniform(-3, 0)
    M, N = al @ v, et @ v; S = (q*M - N/2)**2 + (et @ v**2 - N*N) / 4; ep = 1 / (4 + (8 + 32*q*q*K) / de**2)
    worst = min(worst, S / (ep * (et @ v**2)))
ok('sharper bound on a block', worst >= 1, f'smallest ratio {worst:.2f}')
print(f"\n{'ALL CHECKS PASSED' if not bad else 'FAILED: ' + str(bad)}   ({time.time()-T0:.1f}s)"); sys.exit(bool(bad))
