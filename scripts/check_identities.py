"""Check the algebra in docs/proof.md and the order-60 example with SymPy."""

from itertools import product

import sympy as sp
from certificate import L as Lbit
from certificate import conditions, mixed
from certificate import s as sbit

r, s, k, l, p, q, u, z = sp.symbols("r s k l p q u z")
v = 1 + u
K, L = k**2 + k, l**2 + l
t = K + L


def check(expr, label):
    if not sp.Poly(expr, u, z, k, l, p, q, r, s, modulus=2).is_zero:
        raise ArithmeticError((label, sp.expand(expr)))


def delta2(w, a, b, d, g, sine):
    # delta^2(w) modulo 2 before using g^2 = w^2(g+d) in type H.
    return b * w**4 + a**2 * g**2 + a * w**2 * g + (d * g if sine else 0)


def check_delta():
    # Travailler d'abord en caractéristique zéro. z représente G et r = alpha^2.
    # Les lettres u,k,p,r sont des variables avant réduction.
    def delta(x, sigma_x):
        return sp.expand((x**2 - sigma_x) / 2)

    if sp.cancel(delta(u - 1 / u, u**2 - 1 / u**2) - (u**-2 - 1)) != 0:
        raise ArithmeticError("delta in H")
    if sp.cancel(delta(u**-2 - 1, u**-4 - 1) + u**-2 - 1) != 0:
        raise ArithmeticError("delta(G) in H")
    sk = k**2 - 2 * p
    check(delta(1 - k, 1 - sk) + p + K, "delta(1-k)")
    for sine in (False, True):
        G = z if sine else 1
        sG = z**2 + 2 * z if sine else 1
        sr = r**2 * (1 - 2 * k) ** 2
        D = k * u**2 + (1 - 2 * k) * r * G
        su = u**2 - 2 * D
        sD = sk * su**2 + (1 - 2 * sk) * sr * sG
        check(delta(D, sD) + delta2(u, k, p, r, r * G, sine), "delta iterated")
        # v = 1+u dans le corps de nombres, avant réduction.
        if delta(v, 1 + su) != sp.expand(D + u):
            raise ArithmeticError("delta(v)")
        if sp.expand(delta(D + u, sD + su) - delta(D, sD) - v * D) != 0:
            raise ArithmeticError("delta^2(v)")
    print("delta : identities before and after reduction verified")


def check_hh():
    P = k * u**2 + l * v**2 + u
    g = P**2 + v**2 * P + r * u**2 + s * v**2
    h = g + P
    Q = g**2 + u**2 * (g + r)
    check(Q + h**2 + v**2 * (h + s), "HH elimination")
    R = (
        delta2(u, k, p, r, g, True)
        + delta2(v, l, q, s, h, True)
        + v * (k * u**2 + g)
        + (k**2 + l**2) * Q
    )
    check(g.expand().coeff(u, 4) + t, "HH degree 4")
    check(g.expand().coeff(u, 3) + 1, "HH degree 3")
    check(R.expand().coeff(u, 6) + t**2, "HH degree 6")
    for i in [7, 8]:
        check(R.expand().coeff(u, i), "HH higher terms")
    print("HH : elimination and leading coefficients verified")


def check_mixed():
    g = k * u**2 + l * v**2 + u + s
    Q = t * u**4 + u**3 + (1 + l + s + r) * u**2 + (l + s) ** 2
    R = (
        (p + q + K * (k + l)) * u**4
        + (K + l) * u**3
        + (r * (K + l) + K * (l + s) + l * s + 1 + l) * u**2
        + (r + l + s + 1) * u
        + q
        + r * (l + s)
        + l**2 * s**2
        + l * s
        + l
        + s
    )
    check(Q + g**2 + u**2 * (g + r), "HT first equation")
    raw = delta2(u, k, p, r, g, True) + delta2(v, l, q, s, s, False) + v * (k * u**2 + g)
    check(R + raw + k**2 * Q, "HT second equation")
    change = {l: l + 1, q: q + L}
    Q1 = Q.subs(change, simultaneous=True)
    check(Q1 + Q + v**2, "HT opposite sign")
    # Formules en v, sans supposer de zéro.
    a, b = K + 1 + l**2, r + s + l
    c = p + (r + K) * (k + 1 + s) + k**2 * r + l**2 * s**2 + (K + l) * (K + r + s + s**2)
    U = p + q + K * (k + l) + (K + l) * t
    check(Q + t * v**4 + v**3 + b * v**2 + v + K + r + s**2 + s, "HT Q(v)")
    check(R + (K + l) * Q + U * v**4 + a * v**2 + (b + 1) * v + c, "HT W(v)")
    check(U.subs(change, simultaneous=True) + U, "HT U")
    check((c + t * s**2 + (r + l) * s).subs({r: K, p: k**2 * K}), "HT zero")
    # One full class and the exceptional point.
    Qother = (l + 1) * z**4 + z**3 + z + L**2 + L
    check(sp.rem(Qother, z**2 + z + L, z).expand().coeff(z, 1) + l**2 + 1, "HT remainder")
    # Vérifier les six générateurs du certificat HT.
    encoded = iter(mixed()[0])
    for j in [l, l + 1]:
        h = r + L
        a, b, c = r + 1 + j**2, r + s + j, h * s**2 + (r + j) * s
        W = q * z**4 + a * z**2 + (b + 1) * z + c
        Qv = h * z**4 + z**3 + b * z**2 + z + s**2 + s
        V = q * Qv + h * W
        A = sp.expand(V).coeff(z, 2)
        diff = sp.expand(q * W + (q * z + A) * V)
        for degree in [2, 1, 0]:
            check(
                diff.coeff(z, degree)
                + sum(r**i1 * s**j1 * l**h1 * q**d for i1, j1, h1, d in next(encoded)),
                "HT encoding",
            )
    print("HT : identities verified")


def check_traces():
    Q = (k + l) * u**2 + u + l + r + s
    R = delta2(u, k, p, r, r, False) + delta2(v, l, q, s, s, False) + v * (k * u**2 + r)
    coef = [R.expand().coeff(u, i) for i in range(5)]
    m, d = k + l, l + r + s
    a = coef[4] + m * (1 + m * d) * coef[3] + m**2 * coef[2] + m**3 * coef[1]
    b = coef[0] + d**3 * coef[3] + d**2 * coef[2] + (d + m * d**2) * coef[1]
    # Identité polynomiale sans division, valable aussi lorsque m = 0.
    correction = (coef[1] + coef[3] * u**2) * Q + (coef[1] * m + coef[2] + coef[3] * d) * Q**2
    check(R + a * u**4 + b + correction, "TT reduction, including m=0")
    flip = {k: k + 1, l: l + 1, p: p + K, q: q + L}
    check(a + a.subs(flip, simultaneous=True) + m**2 * (m + 1), "TT opposite signs")
    for ell, ell_bit in [(l, Lbit), (s, sbit)]:
        for i, j in product(range(2), repeat=2):
            sub = {k: r + i, p: r**4 + r**2 + i * (r + r**2), l: ell + j, q: j * (ell**2 + ell)}
            bit = conditions(i, j, ell_bit)
            for x, y in zip([a, b, m, d], bit):
                check(
                    x.subs(sub, simultaneous=True)
                    + sum(r**i1 * s**j1 * l**h1 * z**d for i1, j1, h1, d in y),
                    "TT encoding",
                )
    print("TT : reduction, sign change and generators verified")


def check_example():
    x = sp.symbols("x")
    F = sp.Poly(sp.cyclotomic_poly(60, x), x, domain=sp.ZZ)

    def trace(i):
        return sp.Poly(x ** (i % 60) + x ** ((-i) % 60), x, domain=sp.ZZ).rem(F)

    phi = trace(6)
    if not (phi**2 - phi - 1).rem(F).is_zero:
        raise ArithmeticError("golden ratio")
    pairs = [
        (i, j)
        for i in range(31)
        for j in range(31)
        if (trace(j) - phi * (trace(i) - 1)).rem(F).is_zero
    ]
    roots = sum((1 if i in (0, 30) else 2) * (1 if j in (0, 30) else 2) for i, j in pairs)
    if pairs != [(0, 6), (4, 8), (6, 10), (10, 15), (12, 18), (15, 24), (16, 28)] or roots != 26:
        raise ArithmeticError((pairs, roots))
    print("Phi_60 :", pairs, "giving", roots, "root pairs")


def check_viete():
    a, b, D, c, y = sp.symbols("a b D c y")
    total = -2
    for eta in [1, -1]:
        P = sp.Poly((1 - D) * y**2 + 2 * D * a * y - D * a**2 + D * b**2 / 2 - (1 + eta * c) / 2, y)
        A, B, C = P.all_coeffs()
        total += (B / A) ** 2 - 2 * C / A
    target = 2 * D * ((2 * a * a - b * b + 1) + D * (2 * a * a + b * b - 1)) / (1 - D) ** 2
    if sp.cancel(total - target) != 0:
        raise ArithmeticError("Viete")
    print("Auxiliary bound of nine, Viete identity verified")


if __name__ == "__main__":
    check_viete()
    check_example()
    check_delta()
    check_hh()
    check_mixed()
    check_traces()
