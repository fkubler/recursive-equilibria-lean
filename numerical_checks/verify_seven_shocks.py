"""Checks for Theorem 3 (two households, seven shocks; Section 6, Appendix B.3), with 200 digits. The proof does not use this script.
Part (a): the limits, the table and the inequalities (G1)-(G3), Y(40)<l, the signs used in Steps 3-8.
Part (b): the wealths of the six-weight equilibrium solve the recursion, are nonnegative, and vanish where a weight rises.
Part (c): for nearby sigma the modified rule is an equilibrium and is Markov.
Run:  python3 verify_seven_shocks.py      Needs mpmath."""
import sys, time
from multiprocessing import Pool
from mpmath import mp, mpf, findroot, sqrt, matrix, lu_solve, nstr
mp.dps = 200; T0 = time.time(); bad = []; D = mpf
def ok(name, c, info=''):
    print(('PASS ' if c else 'FAIL ') + name + (f'   [{info}]' if info != '' else ''), flush=True); c or bad.append(name)
be, q, r, l, z, R = D('.9'), D('.25'), D('.92'), D('.921'), D('.33'), D('6.2'); pi = D('.022') * (1-q) * r**3 / be**2; TOL = D(10)**-30
f0 = lambda x: D(1)/6 - 1/x + (x-z)/x**3; h0 = lambda x: x*x + R - x; G0 = lambda x: R + (f0(D(1)) - f0(x)) / D('.022')
table = {'.920':(6.16690,6.12640),'.921':(6.16713,6.12724),'.960':(6.18136,6.16160),'.970':(6.18595,6.17090),'.990':(6.19538,6.19010),'1.01':(6.20444,6.21010),
         '1.02':(6.20862,6.22040),'1.09':(6.22599,6.29810),'1.17':(6.21044,6.39890),'1.20':(6.19369,6.44000),'1.24':(6.16219,6.49760),'1.28':(6.12067,6.55840)}

def run(n):
    eps = D(10)**-n
    tag = f'eps={nstr(eps,2)}: '; de = eps**7; Q13 = be - q - pi - de; al = Q13 / (1 - be + eps); pb = pi + al*eps
    u = {1:1/eps, 2:1/eps, 3:eps, 4:D(1), 5:D(1), 6:D(1), 7:D(1)}; k = {1:eps**2, 2:eps, 3:1/(al*eps), 4:eps, 5:eps, 6:eps**-5, 7:eps**-3}
    e1 = {1:1-eps/6, 3:z*eps, 4:D('.1'), 5:D('.1'), 6:D('.05'), 7:D('.5')}; e2 = {1:eps**2, 2:eps/r, 3:1-R*eps, 4:1/(1+l), 5:D(5)/9, 6:D(10)/17, 7:D('.1')}
    Q = {1:{1:q,4:pi,5:de,3:Q13}, 3:{3:be-eps,4:eps}, 4:{2:be}, 2:{1:be}, 5:{6:be}, 6:{7:be}, 7:{1:be}}
    def g1(s, x, sg=None):
        e = 1 - (1/r + eps*sg)*eps if s == 2 else e1[s]
        return k[s] * (1+u[s]*x)**2 / x**3 * ((1-e)*u[s]*x - e)
    g2 = lambda s, x: k[s] * (1+u[s]*x)**2 * (1 - e2[s] - e2[s]*u[s]*x)
    f = lambda x: g1(1,x) + al*g1(3,x); h = lambda x: g2(1,x) + al*g2(3,x)
    def Y(v):
        w = r
        for _ in range(40): w = r + r*eps*be*v / ((1-q)*w*w)
        return w - eps
    def eta(a, x): # g2(6,.)+rhs=0, i.e. (1+t)^2 (7-10t)/17 = -eps^5 rhs
        c = (be*g2(7,a) + be**2/(1-q)*h(x)) * eps**5; t = D('.7')
        for _ in range(40): t = D('.7') + D('1.7')*c / (1+t)**2
        return t
    xh = findroot(lambda x: (f(x)-f(D(1))), ((67+sqrt(D(133)))/66, D('1.19'))); eh = eta(D(1), xh)
    const = lambda x, e: f(x) + pb*g1(4,min(x,l)) + de*(g1(5,D('.8')) + be*g1(6,e)); Psi = lambda v, sg: pb*be*g1(2,Y(v),sg)
    A = const(D(1),eh) + Psi(h(D(1)),D(0)); sg = -A / (Psi(h(D(1)),D(1)) - Psi(h(D(1)),D(0)))
    ok(tag+'sigma is close to its limit, all d(s)>0', abs(sg - D('1.8866')) < .01 and all(1-e1.get(s,1-(1/r+eps*sg)*eps)-e2[s] > 0 for s in u), f'sigma={nstr(sg,8)}, x-hat={nstr(xh,8)}, smallest d={nstr(eps**2*sg,3)}')
    ok(tag+'recursion defining Y and eta', all(abs(g2(2,Y(D(v)))+be*v/(1-q)) < TOL/eps for v in (0,6,40)) and abs(g2(6,eh)+be*g2(7,D(1))+be**2/(1-q)*h(xh))*eps**5 < TOL)
    # part (a)
    res = []
    for e in (D('.7'), eh, D('.71')):
        p1 = lambda x: const(x,e); p2 = lambda x: h(x) + pb*g2(4,min(x,l))
        slope = Psi(D(1),sg) - Psi(D(0),sg)
        def Gam(x):                                # secant; Psi is nearly affine
            v = (-p1(x) - Psi(D(0),sg)) / slope
            for _ in range(40): v += (-p1(x) - Psi(v,sg)) / slope
            return v
        X = [D('.91') + D(i)*D('.37')/370 for i in range(371)]; G = [Gam(x) for x in X]; P = [p2(x) for x in X]; tol = 1e-5 if eps < 1e-10 else 1e-3
        res += [max(max(abs(a-G0(x)), abs(b-h0(x))) for a, b, x in zip(G,P,X)) < tol]
        up = [b > a for a, b in zip(G,G[1:])]; m = up.index(False); res += [all(up[:m]) and not any(up[m:]) and 1.09 <= X[m] <= 1.11, all(a-b > c-d for a,b,c,d in zip(G,P,G[1:],P[1:])), Y(D(40)) < l]
        if eps < 1e-10: res += [all(6.1668 < Gam(x) < 6.1673 and 6.1263 < p2(x) < 6.1274 for x in (r-eps,r,D('.9205'),l))]
    ok(tag+'closeness to the limits, (G1), (G2), (G3), Y(40)<l', all(res))
    ok(tag+'eta(a,x) in [.7,.71], increasing; g1(6,.) decreasing', D('.7') < eta(D('.99'),D('.99')) < eta(D(1),D('.99')) < eta(D(1),xh) < D('.71') and g1(6,D('.7')) > g1(6,D('.705')) > g1(6,D('.71')))
    # parts (b), (c)
    def rule(x, x7, sg):
        e = eta(D(1), x7); S = ['1a','1b','3a','3b','4','2','5','6','7']; rat = dict(zip(S,[x,x7,x,x7,l,Y(h(x)),D('.8'),e,D(1)]))
        def nxt(s, j): return ('1a' if s == '2' else '1b' if s == '7' else s) if j == 1 else '3'+s[1] if j == 3 else str(j)
        Z = {}
        for hh in (1,2):
            M = matrix(9,9); b = matrix(9,1)
            for i, s in enumerate(S):
                j0 = int(s[0]); M[i,i] += 1; b[i] = g1(j0,rat[s],sg) if hh == 1 else g2(j0,rat[s])
                for j, c in Q[j0].items(): M[i,S.index(nxt(s,j))] -= c
            t = lu_solve(M,b); Z[hh] = {s:t[i] for i, s in enumerate(S)}
        good = all(Z[hh][s] >= -TOL for hh in (1,2) for s in S) and abs(Z[1]['1a']) < TOL
        for s in S:
            for j in Q[int(s[0])]:
                t = nxt(s,j); good &= not (rat[t] > rat[s] and abs(Z[1][t]) > TOL) and not (rat[t] < rat[s] and abs(Z[2][t]) > TOL)
        inp = [(j, rat[s], rat[nxt(s,j)]) for s in S for j in Q[int(s[0])]]; markov = all(not (a[0] == b[0] and a[1] == b[1] and a[2] != b[2]) for a in inp for b in inp)
        return good, markov, len(set(rat.values()))
    g, m, n = rule(D(1), xh, sg); ok(tag+'part (b): equilibrium, six ratios, not Markov', g and not m and n == 6)
    out = []; info = []
    for rel in ('1e-3','-1e-3','1e-9','-1e-9'):
        s1 = sg*(1+D(rel)); x7 = lambda x: findroot(lambda t: f(t)-f(x), (xh, xh+D('1e-4')))
        x = findroot(lambda x: const(x,eta(D(1),x7(x))) + Psi(h(x),s1), (D(1), D(1)-D(rel))); g, m, n = rule(x, x7(x), s1); out.append(g and m and n == 7 and x != 1); info.append(nstr(x-1,3))
    ok(tag+'part (c): Markov equilibrium with seven ratios for nearby sigma', all(out), 'x-1 = '+', '.join(info))
    return bad

if __name__ == '__main__':
    ok('table of limits', all(abs(G0(D(k))-v[0]) < 6e-6 and abs(h0(D(k))-v[1]) < 6e-6 for k, v in table.items()))
    with Pool(2) as p: bad += sum(p.map(run, (6, 12)), [])
    print(f"\n{'ALL CHECKS PASSED' if not bad else 'FAILED: ' + str(bad)}   ({time.time()-T0:.1f}s)")
    sys.exit(bool(bad))
