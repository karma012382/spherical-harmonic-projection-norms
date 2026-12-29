"""Exact replay of the tables. Python 3.10+ with only the standard library."""
from fractions import Fraction as Q
from math import comb, factorial, prod, lcm
from pathlib import Path
import ast
import sys
import json

ROOT = Path(__file__).resolve().parent
flip = int('--force-fail' in sys.argv)
bad, count = [], 0


def check(ok, key):
    global count
    count += 1
    if not ok:
        bad.append(key)


def evaluate(a, t):
    v = 0
    for c in reversed(a):
        v = t*v+c
    return v


def zonal(d, r):
    """Monic solution of the spherical differential equation."""
    a = [Q(0)]*(r+1)
    a[r] = Q(1)
    for j in range(r-2, -1, -2):
        a[j] = -a[j+2]*Q((j+2)*(j+1), (r-j)*(r+j+d-2))
    return a


def decomposition(d, p):
    v, out = list(p), {}
    for r in range(len(v)-1, -1, -2):
        z = zonal(d, r)
        out[r] = v[r]*sum(z)
        v = [a-v[r]*b for a, b in zip(v, z)][:r]
    check(not any(v), 'triangular')
    return out


def weight(d, k, e):
    return prod(Q(d-1+2*i, d+2*e+2*k-2+2*i) for i in range(k))


T = [[1], [0, 1]]
for m in range(2, 25):
    T.append([2*a-b for a, b in zip([0]+T[-1], T[-2]+[0, 0])])


def product(d, m, r):
    k, e = divmod(r, 2)
    return weight(d, k, e)*T[m][r]*prod(
        Q(d-2*i, d+2*e+4*k+2*i-2) for i in range(1, (m-r)//2+1))


def expansions():
    maxima = [1, 1, 2, 4, 8, 20, 48, 112, 256, 576, 1280, 2816, 6912]
    for m in range(1, 25):
        n, e = divmod(m, 2)
        # q_T including the odd prefactor, compared with the recurrence.
        q = [(-1)**(n-i)*m*2**(2*i+e+flip*e)*Q(factorial(n+i+e-1),
              2*factorial(n-i)*factorial(2*i+e)) for i in range(n+1)]
        check(q == T[m][e::2], ('q_T', m))
        M = max(map(abs, T[m]))
        if m <= 12:
            check(M == maxima[m], ('max', m))
        if m >= 2:
            S = sum((1 if j == 0 else 2)*max(map(abs, T[j])) for j in range(e, m, 2))
            check(3*S <= 2*M, 'tail')
        for d in list(range(2, 33))+[51, 52, 64, 128, 256]:
            z = decomposition(d, T[m])
            for r, v in z.items():
                check(product(d, m, r) == v and (m == 1 or abs(v) < M), 'product')
    print('Chebyshev maxima', maxima[2:])
    for n, total in enumerate((3, 17, 99, 577, 3363, 19601), 1):
        f = factorial(2*n)
        ff = f*(1+f)**n
        check(sum(map(abs, T[2*n])) == total and T[2*n][-1] == 2**(2*n-1), 'sum')
        if n <= 3:
            check(ff == [6, 15000, 269859859920][n-1], 'factorial')
        else:
            check((ff+5*10**([19, 35, 56][n-4]))//10**([20, 36, 57][n-4])
                  == [1066, 2283, 5786][n-4], 'scientific')
        print('even', 2*n, 'top, sum, factorial', T[2*n][-1], total, ff)


def sturm(poly):
    seq = [list(map(Q, poly)), [Q(i)*v for i, v in enumerate(poly) if i]]
    while len(seq[-1]) > 1:
        a, b = seq[-2][:], seq[-1]
        while len(a) >= len(b):
            c = Q(a[-1], b[-1])
            for j, v in enumerate(reversed(b)):
                a[-1-j] -= c*v
            while a and not a[-1]:
                a.pop()
        if not a:
            raise ValueError('multiple root')
        seq.append([-v for v in a])
    def changes(t):
        s = [u > 0 for f in seq if (u := evaluate(f, t))]
        return sum(a != b for a, b in zip(s, s[1:]))
    return changes(-1), changes(1)


def odd():
    p = [0, -499500, 0, 1994000, 0, -1592000]
    check(Q(p[5], 100000) == -Q(398, 25), 'quintic')
    for sign in (1, -1):
        h = [100003]+[sign*j for j in p[1:]]
        v = sturm(h)
        check(v[0] == v[1] and min(evaluate(h, t) for t in (-1, 1)) == 2503, 'Sturm')
        print('Sturm variations', sign, *v)
    for d in range(2, 257):
        q = decomposition(d, p)[3]*Q(1, 100003)
        check(q == Q(2000*(d-1)*(997*d-1978), 100003*(d+2)*(d+6)), 'quintic value')
        check((q > abs(product(d, 5, 3))) == (d <= 7), 'quintic margin')
        if d == 7:
            check((q, abs(product(d, 5, 3))) == (Q(6668000, 1300039), Q(200, 39)), 'seven')
        c, m = Q(d+2, 3), abs(product(d, 3, 1))
        check(c-m*m == Q((d-1)*(d-10)**2, 3*(d+2)**2), 'cubic')
        check((c <= 4) == (d <= 10), 'cubic contact')
    check(2*(abs(T[3][3])+abs(T[5][3])) == 48 < abs(T[7][3]) == 56, 'odd seven')


# Exact 4*cos(i*pi/n) as a+b*sqrt(D), with 0 <= i <= n//2.
COS = {2: (1, [(4, 0), (0, 0)]), 3: (1, [(4, 0), (2, 0)]),
       4: (2, [(4, 0), (0, 2), (0, 0)]), 5: (5, [(4, 0), (1, 1), (-1, 1)]),
       6: (3, [(4, 0), (0, 2), (2, 0), (0, 0)])}


def cosine(n, i):
    j = i % (2*n)
    j = min(j, 2*n-j)
    s = 1 if 2*j <= n else -1
    return tuple(s*v for v in COS[n][1][min(j, n-j)])


def sign(n, a, b):
    if a == 0 or a*b >= 0:
        v = a+b
    else:
        v = a*(a*a-COS[n][0]*b*b)
    return int(v > 0)-int(v < 0)


def nodes(n, k, d):
    u = [product(d, 2*j, 2*k)*(1 if j == n else 2) for j in range(k, n+1)]
    return [tuple(sum(v*cosine(n, i*j)[h] for j, v in enumerate(u, k)) *
                  Q(1 if i in (0, n) else 2, 8*n) for h in range(2)) for i in range(n+1)]


def thresholds():
    for n, target in enumerate(((8, 2), (19, 7, 2), (34, 15, 7, 2),
                                (54, 24, 13, 7, 2), (78, 36, 21, 13, 7, 2)), 2):
        for k, first in enumerate(target, 1):
            for d in range(2, first):
                signs = {(-1)**i*sign(n, *p) for i, p in enumerate(nodes(n, k, d))}
                check({1, -1} <= signs, ('mixed', n, k, d))
            rows = []
            for d in range(first, first+n-k+1):
                scale = prod(d+4*k+2*j for j in range(n-k))*Q(1, weight(d, k, 0))
                rows.append([tuple((-1)**(n-k+i)*v*scale for v in p)
                             for i, p in enumerate(nodes(n, k, d))])
            for col in zip(*rows):
                while col:
                    check(sign(n, *col[0]) >= 0, 'forward difference')
                    col = [(c-a, f-b) for (a, b), (c, f) in zip(col, col[1:])]
        print('even thresholds', 2*n, *target)
    for m in range(3, 121):
        n, e = divmod(m, 2)
        first = 6+(4+m-3)//(m-2)
        for d in range(2, 20):
            v = Q(n*(m-1+e), d+2*m-4)-Q(m+2, 4)+1
            check(4*(d+2*m-4)*v == 4-(m-2)*(d-6) and (v <= 0) == (d >= first), 'second')
    for j in range(6):
        check(disc(11+j, 11) == 52*j**3+1229*j*j+7769*j+5467, 'infinite polynomial')
    check(terms(10, 12) == [10232640, -27251136, 18523648, -1457464], 'four terms')
    Y = [Q(1369, 1840), Q(171, 460), Q(1, 460), Q(9, 1840)]
    check([phi(3, 19, Q(i, 4)) for i in (0, 1, 3, 4)] == Y, 'four nodes')
    check(phi(3, 18, Q(3, 4)) == -Q(1, 176), 'neighbor')
    for n, d, h in zip(range(3, 11), (19, 15, 13, 13, 12, 12, 12, 12),
                        (-2565, 1305, 603, 9117, 5088, 14824, 28800, 47688)):
        check(disc(n, d) == h, 'discriminant')
        print('third', n, d, h)
        if n in (4, 6, 10):
            root = {4: Q(9, 11), 6: Q(25, 28), 10: Q(81, 86)}[n]
            check(phi(n, d-1, root) == phi(n, d-1, 1) == 0, 'two roots')
            y = (2*root-1)**2
            check(y < Q(1, 2) if n == 4 else y < Q(3, 4) if n == 6 else
                  0 < 8*y-5 and (8*y-5)**2 < 5, 'cosine position')
        elif n != 3:
            check(phi(n, d-1, 1) < 0, 'endpoint')
    for n in range(3, 30):
        for d in range(2, 25):
            a = d+4*n-8
            check(16*a*(a+2)*phi(n, d, 1) == (2*n-3)*(d-4)*((d-10)*(n-2)-8), 'end sign')
            check(disc(n, d) == 16*a*a*(a+2)*phi(n, d, Q((d+6)*n+d-14, 4*a)), 'minimum')
    print('four terms', terms(10, 12), 'sum', disc(10, 12))


def phi(n, d, s):
    a = d+4*n-8
    return (s*s-Q((d+6)*n+d-14, 2*a)*s+Q(2*n*n+n-2, 16)
            -Q((n*n-1)*(2*n-3), 2*a)+Q(n*(n-1)*(2*n-3)*(2*n-1), 2*a*(a+2)))


def terms(n, d):
    a = d+4*n-8
    b = a+2
    return [8*n*(n-1)*(2*n-3)*(2*n-1)*a, -8*(n-1)*(n+1)*(2*n-3)*a*b,
            (2*n*n+n-2)*a*a*b, -b*((d+6)*n+d-14+flip)**2]


def disc(n, d):
    return sum(terms(n, d))


def low():
    rows = {
        2: '16/3 10/3 3 1 0 1', 3: '6 4 24/7 14/9 16/21 64/35',
        4: '13/2 9/2 15/4 2 3/2 5/2', 7: '82/11 60/11 48/11 22/7 240/77 128/33',
        8: '23/3 17/3 14/3 7/2 7/2 21/5', 24: '63/7 7 46/7 253/42 253/42 575/91',
        51: '522/55 412/55 80/11 3920/561 3920/561 4160/583',
        52: '133/14 105/14 51/7 1275/182 1275/182 901/126',
        64: '163/17 129/17 126/17 1953/272 1953/272 1365/187'}
    for d in range(2, 257):
        A = Q(8*(d*d-1), (d+2)*(d+4))
        H = Q(8*(d-1)*(d-2), d*(d+4))
        B = Q((d-1)*(d+4), 3*d) if d <= 7 else H
        check(1 <= B <= A < 8 and A == product(d, 4, 4) and H == -product(d, 4, 2), 'quartic')
        check((H > 7) == (d >= 52), 'quartic switch')
        if d <= 7:
            a = 1+2*Q(2-d, d+4)
            check(a == Q(8-d, d+4) and Q(1, 11) <= a <= 1 and 4*Q(d-1, d*(1+a)) == B, 'secant')
        L = max(8*d+4, 12*d-24)
        if d in rows:
            out = [Q(10*d+12, d+4), Q(8*d+4, d+4), 1+Q(L+2*d, 2*d+8), B, H, A]
            check(out == list(map(Q, rows[d].split())), ('quartic row', d))
            print('quartic', d, *out)
        if d >= 7:
            C = Q(48*(d-2)*(d*d-1), (d+2)*(d+4)*(d+8))
            U = sum(abs(a) for a, b in nodes(3, 1, d)) if d < 14 else Q(18*(d-1), d)
            check((C > 32) == (d >= 38), 'sextic switch')
            if d < 14:
                check(U == Q('320/77 14/3 1792/351 192/35 64/11 55/9 1408/221'.split()[d-7]), 'six')
            check(C == -product(d, 6, 4) and max(U, product(d, 6, 6), 1) <= C < 48, 'sextic')
    for n, samples in ((2, [(0, -2), (Q(1, 2), 8), (1, -2)]),
                       (3, [(0, -Q(20, 3)), (Q(1, 4), 16), (Q(3, 4), -Q(16, 3)), (1, 2)])):
        for j in range(n+1):
            check(sum(w*s**j*(1-s)**(n-j) for s, w in samples) == 2*(j == 1), 'quadrature')


def dual(u, v):
    if 2*v >= 3*u-1:
        return 1+8*(v-u)
    if v >= u:
        return 1+Q(2*(u-1)**2, 2*u-1-v)
    if 2*v >= u:
        return Q(2*u*u, v)-1
    return 8*(u-v)-1


def inverse(d, r, z):
    u = Q(1, d)+Q(d-1, d*r)
    v = Q(weight(d, 2, 0), z)+Q(6, d+4)*u-Q(3, (d+2)*(d+4))
    return u, v


def forms(d, L):
    m = [Q(1)]
    for j in range(L+2):
        m.append(m[-1]*Q(2*j+1, 2*j+d))
    return [[Q(sum(c*m[i+j] for j, c in enumerate(a[::2])), sum(a))
             for i in range(L+1)] for a in (zonal(d, 0), zonal(d, 2), zonal(d, 4))]


def eigen(d, p):
    sq = [sum(p[i]*p[2*j-i] for i in range(len(p)) if 0 <= 2*j-i < len(p))
          for j in range(len(p))]
    den, a, b = [sum(u*v for u, v in zip(sq, h)) for h in forms(d, len(p)-1)]
    return Q(a, den), Q(b, den)


def kernels():
    rows = {3: '8/11 29/33 5/8 113/137', 4: '9/11 21/23 11/15 27/31',
            8: '91/97 493/511 35/39 17/18', 24: '667/673 6321/6363 713/725 1813/1834',
            64: '1449/1451 28337/28371 1491/1495 7611/7628'}
    for d in range(2, 65):
        eps = []
        for l in range(2, 13):
            r, z = eigen(d, [0]*l+[1])
            a = 2*l+d
            check(r == Q(2*l, a) and z == Q(4*l*(l-1), a*(a+2)), 'power kernel')
            u, v = inverse(d, r, z)
            check(1-3*u+2*v == Q((d-1)*(d+l), 2*l*(l-1)), 'region')
            y = dual(u, v)-1
            check(y == Q(2*(d-1)*(d+2*l-1), l*(l-1)), 'joint')
            if l in (3, 4):
                h = Q(8*d+4, d+4)*(Q(1, r)+Q(1, z)-2)
                t = (2*d+1)*(d*d+6*l*d+8*l)
                check(Q(h, h+2) == Q(t, t+2*l*(l-1)*(d+4)), 'tight')
                eps.extend((Q(y, y+2), Q(h, h+2)))
        if d in rows:
            check(eps == list(map(Q, rows[d].split())), ('ratios', d))
            print('ratios', d, *eps)
    r, z = eigen(3, [-Q(9, 8), 0, 0, 0, 0, 0, 8])
    u, v = inverse(3, r, z)
    check((r, z) == (Q(64768, 105335), Q(1844224, 3939529)) and
          dual(u, v) == Q(4812689057305, 1848816695616) > 1+8*(v-u) == Q(14218055, 5467836), 'region change')
    for i in range(8, 41):
        u = Q(i, 8)
        check(dual(u, u) == 2*u-1 and dual(u, u*Q(1, 2)) == 4*u-1 and
              dual(u, (3*u-1)*Q(1, 2)) == 4*u-3, 'seams')
    for n in range(1, 9):
        for b in [Q(3, 2), Q(2), Q(5, 3), Q(7, 4), Q(3)]:
            e = Q(b**n-1, b**n+1)**2
            c = Q(1, b-1)
            S = 1-Q(1, (2*c+1)**2)
            check(evaluate(T[n], Q(2, S)-1) == Q(1+e, 1-e), 'slope identity')
    f = lambda a: (2*a+1)**4-14*(2*a+1)**2+9
    check(f(Q(1325140769, 10**9)) < 0 < f(Q(1325140770, 10**9)) and
          2*707106781**2 < 10**18 < 2*707106782**2, 'slope intervals')


def ldl(d, L, weights):
    h = [sum(u*v for u, v in zip(row, weights)) for row in zip(*forms(d, L))]
    pivots = []
    for p in (0, 1):
        N = (L-p)//2+1
        mat = [[h[p+i+j] for j in range(N)] for i in range(N)]
        for i in range(N):
            v = mat[i][i]
            check(v > 0, ('pivot', d, L, p, i))
            if v <= 0:
                return []
            pivots.append(v)
            for j in range(i+1, N):
                a = Q(mat[i][j], v)
                for k in range(j, N):
                    mat[j][k] -= a*mat[i][k]
    return pivots


def witness(d, data):
    L, p, u = (data[k] for k in ('l', 'par', 'u'))
    check(p in (0, 1) and 2*(len(u)-1)+p == L, 'witness degree')
    poly = [Q(0)]*(L+1)
    for j, t in enumerate(u):
        for i, a in enumerate(zonal(d, 2*j+p)):
            poly[i] += Q(t)*a
    r, z = eigen(d, poly)
    check(0 < r < 1 and 0 < z < 1, 'positive spectrum')
    return r, z


def lean_values(a, b):
    den = lcm(a.denominator, b.denominator)
    return f'{int(den*a)} {int(den*b)} {den}'


def encoded(v):
    v = Q(v)
    return '⟨%d,%d,%d⟩' % (max(0, v.numerator), max(0, -v.numerator), v.denominator)


def certificates():
    src = ROOT.joinpath('HarmonicCertificates.lean').read_text('utf8')

    for d, t, j, N, G, nu, w, offset in [
            (3, 7, 4, 2295421, 7144, '11989/16384', '1/8', 325763),
            (8, 16, 9, 2849779, 5334, '3225/4096', '1/2', 181505),
            (24, 41, 23, 2951879, 4311, '3333/4096', '2/3', 107063),
            (64, 100, 55, 2969233, 257, '6745/8192', '17/24', 92549)]:
        C = json.loads(ROOT.joinpath('certificates', f'{d}.json').read_text('utf8'))
        check(C['d'] == d and (C['tight']['l'], C['joint']['l']) == (t, j) and
              (C['tight_dual']['l'], C['joint_dual']['l']) == (t-1, j-1), 'degrees')
        b = Q(8*d+4, d+4)
        beta = Q(C['tight_dual']['beta'])
        r, z = witness(d, C['tight'])
        check(f'theorem tight{d} : tight {d} {lean_values(r, z)} :=' in src, 'tight link')
        check(b*(Q(1, r)+Q(1, z)-2) <= 2, 'tight primal')
        v = Q((1+beta)**2, 2+Q(2, b))
        pt = ldl(d, t-1, (v, -1, -beta**2))
        r, z = witness(d, C['joint'])
        u, y = inverse(d, r, z)
        check(f'theorem joint{d} : joint {d} {lean_values(r, z)} {lean_values(u, y)} :=' in src, 'joint link')
        norm = dual(u, y)
        check(2*y >= 3*u-1 and norm <= 3 and norm*10**6//1 == N, 'joint primal')
        c = C['joint_dual']
        lo, hi, slope, intercept = map(Q, c['lines'][0])
        check(len(c['lines']) == 1 and lo == Q(d-1, 2*d-1) < hi == Q(nu) == Q(c['nu'])
              and slope == Q(w) and intercept*2**20 == offset, 'line data')
        A, H = 8*weight(d, 2, 0), -product(d, 4, 2)
        K = 2+A-H
        gap = min(Q(A*x, K*x+H)-intercept-slope*x for x in (lo, hi))
        check(K > 0 and H > 0 and gap > 0 and gap*10**6//1 == G, 'line gap')
        for label, x in [('Left', lo), ('Right', hi)]:
            coords = f'{d} {x.numerator} {x.denominator} {slope.numerator} {slope.denominator} {offset}'
            check(f'theorem gap{label}{d} : line {coords} :=' in src, 'endpoint link')
        for name, degree, coeffs in [('separate', t, (v, -1, -beta**2)),
                                     ('ceiling', j, (hi, -1, 0)),
                                     ('affine', j, (intercept, slope, -1))]:
            for parity in [0, 1]:
                n = (degree+1-parity)//2
                label = f'{name}{d}Parity{parity}'
                args = ' '.join(map(encoded, coeffs))
                check(f'{label}Check : block {d} {n} {parity} {args} {label} = true' in src, 'block link')
        pn = ldl(d, j-1, (hi, -1, 0))
        pw = ldl(d, j-1, (intercept-flip*(d == 8), slope, -1))
        check((len(pt), len(pn), len(pw)) == (t, j, j), 'dual counts')
        print('dimension, tight, joint, beta, norm floor, gap floor, pivots',
              d, t, j, beta, N, G, len(pt)+len(pn)+len(pw))


def hessian():
    # Coefficients of the bidegree (2,2) polynomial by differentiation
    # versus the sum of squares in Section 9.
    for d in range(2, 7):
        A, B = {}, {}

        def plus(dst, i, j, k, l, a):
            key = tuple(sorted((i, j))+sorted((k, l)))
            dst[key] = dst.get(key, 0)+a

        for i in range(d):
            for j in range(d):
                m = [i, i, j, j]
                c = Q(3 if (i == 0) != (j == 0) else 1, 2)
                for u in range(4):
                    for v in range(4):
                        if u != v:
                            x, y = [m[t] for t in range(4) if t not in (u, v)]
                            plus(A, x, y, m[u], m[v], c)
                plus(B, i, j, i, j, 6)
                if i < j:
                    b = 6 if i == 0 else 2
                    plus(B, i, i, j, j, b)
                    plus(B, j, j, i, i, b)
                    plus(B, i, j, j, i, 12 if i == 0 else -4)
        check(A == B and sum(A[0, 0, j, j] for j in range(d)) == 6*d, 'Hessian')


def convex():
    table = {2: 162840, 3: 210764, 4: 262668, 5: 317356, 8: 489654, 24: 1442721, 64: 3840967}
    for d in range(2, 273):
        D = d-1
        g = lambda x: 2*x**3+(D-6)*x*x-D
        lo, hi = Q(1), Q(3)
        for _ in range(44):
            mid = (lo+hi)*Q(1, 2)
            if g(mid) > 0:
                hi = mid
            else:
                lo = mid
        a = (6*lo-lo*lo-1)*Q(1, 8)
        b, y = Q(a, lo*lo), Q(12*a, lo)
        t = Q(3*lo-1, 6*lo-lo*lo-1)
        check(0 < t < 1 and a*t*t+Q(y, 2)*t*(1-t)+b*(1-t)**2 == 1 and
              y*y == 144*a*b, 'convex extremizer')
        bot = 12*a+D*y
        top = bot+6*(hi-lo)
        check(g(lo) <= 0 < g(hi) and 6*d < bot <= top < 6*d+6, 'convex interval')
        if d >= 5:
            bound = Q(6*D*D, D-1)
            check(top <= bound < 6*d+Q(21, D), 'convex estimate')
        else:
            check((top+12*(D-1))**2 <= 288*D*D, 'convex small')
        if d in table:
            a0 = (bot*10000+Q(1, 2))//1
            check(a0 == (top*10000+Q(1, 2))//1 == table[d], ('rounded', d, a0))
            print('convex', d, 'rounded x10000', a0)


def main():
    tree = ast.parse(Path(__file__).read_text('utf8'))
    divs = sum(isinstance(x, ast.Div) for x in ast.walk(tree))
    floats = sum(isinstance(x, ast.Constant) and isinstance(x.value, (float, complex)) for x in ast.walk(tree))
    check(divs == floats == 0, 'syntax')
    for fn in (expansions, odd, thresholds, low, kernels, hessian, convex, certificates):
        fn()
    print(f'FloatOps={floats} AstDiv={divs} TOTAL={count} BAD={len(bad)} EXIT={int(bool(bad))}')
    if bad:
        print('First errors', bad[:10])
    return int(bool(bad))


if __name__ == '__main__':
    sys.exit(main())

