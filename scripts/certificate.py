"""Construct the polynomial systems and check row spans over F_2."""

from itertools import product


class P(frozenset):
    """Polynôme sur F_2 en r,s,L,U, sous forme d'ensemble d'exposants."""

    def __add__(self, other):
        return P(self ^ convert(other))

    __radd__ = __add__

    def __mul__(self, other):
        terms = set()
        for a, b, c, d in self:
            for e, f, g, h in convert(other):
                terms.symmetric_difference_update(((a + e, b + f, c + g, d + h),))
        return P(terms)

    __rmul__ = __mul__

    def __pow__(self, n):
        if n == 0:
            return one
        if n == 1:
            return self
        if n % 2:
            return self * (self ** (n - 1))
        return P((2 * a, 2 * b, 2 * c, 2 * d) for a, b, c, d in self ** (n // 2))

    def degree(self):
        return max(map(sum, self), default=-1)


one = P([(0, 0, 0, 0)])
r = P([(1, 0, 0, 0)])
s = P([(0, 1, 0, 0)])
L = P([(0, 0, 1, 0)])
U = P([(0, 0, 0, 1)])


def convert(t):
    if isinstance(t, int):
        return one if t % 2 else P()
    return t


def conditions(i, j, ell):
    # k0 = r, p0 = r^4 + r^2, l0 = ell, q0 still unknown.
    k = r + i
    l = ell + j
    p = r**4 + r**2 + i * (r**2 + r)
    dq = j * (ell**2 + ell)
    m, d = k + l, l + r + s
    # R(u) = (p+q) u^4 + c3 u^3 + c2 u^2 + c1 u + c0 + q.
    c3 = k
    c2 = k * r + l * s + k
    c1 = r
    c0 = k**2 * r**2 + l**2 * s**2 + l * s + r
    # Use m u^2 + u + d = 0 to write u, u^2 and u^3 in terms of u^4.
    A = p + dq + c3 * m * (1 + m * d) + c2 * m**2 + c1 * m**3
    B = c0 + dq + c3 * d**3 + c2 * d**2 + c1 * (d + m * d**2)
    return A, B, m, d


def system(counts):
    two_zeros = sum(counts) == 5
    ell = s if two_zeros else L
    rows = [conditions(i, j, ell) for i, j in product(range(2), repeat=2)]
    # Une classe double donne q0 = B. Avec les deux zéros, q0 est déjà connu.
    q0 = s**4 + s**2 if two_zeros else rows[counts.index(2)][1]
    generators = []
    nonzero = r * s
    for n, (A, B, m, d) in zip(counts, rows):
        a, b = A + q0, B + q0
        if n == 2:
            generators.extend([a, b])
            nonzero *= m
        if n == 1:
            generators.append(m**4 * b**2 + a * b + d**4 * a**2)
    conclusions = [r**4 + r, s**4 + s, (r + 1) * (s + 1)] if two_zeros else [r + 1, s + 1, L**2 + L]
    return [g for g in generators if g], [(nonzero * g) ** 2 for g in conclusions]


def mixed():
    generators = []
    t = r + L**2 + L
    for l in [L, L + 1]:
        a = r + 1 + l**2
        b = r + s + l
        c = t * s**2 + (r + l) * s
        A = U * b + t * a
        B = U + t * (b + 1)
        C = U * (s**2 + s) + t * c
        generators.extend([a * U + B * U + A**2, (b + 1) * U + C * U + A * B, c * U + A * C])
    return generators, [U**2]


def monomials(degree, dims):
    for k in range(degree + 1):
        for d in range(k + 1 if dims == 4 else 1):
            for c in range(k - d + 1 if dims >= 3 else 1):
                for b in range(k - c - d + 1):
                    yield k - b - c - d, b, c, d


def certify(label, equations, dims, bound):
    generators, targets = equations
    columns = {m: 1 << i for i, m in enumerate(monomials(bound, dims))}
    pivots = {}

    def vector(f, shift=(0, 0, 0, 0)):
        i, j, k, h = shift
        return sum(columns[a + i, b + j, c + k, d + h] for a, b, c, d in f)

    def reduce_row(v):
        while v:
            j = v.bit_length() - 1
            if j not in pivots:
                break
            v ^= pivots[j]
        return v

    for f in generators:
        for shift in monomials(bound - f.degree(), dims):
            row = reduce_row(vector(f, shift))
            if row:
                pivots[row.bit_length() - 1] = row
    if any(reduce_row(vector(g)) for g in targets):
        raise ArithmeticError((label, bound, "outside the row span"))
    print(label, bound, len(columns), len(pivots))


def main():
    print("case    degree columns rank")
    certify("HT 3+3 ", mixed(), 4, 15)
    for counts in product(range(3), repeat=4):
        if sum(counts) in (5, 6):
            label = "TT " + "".join(map(str, counts))
            dims, bound = (2, 20) if sum(counts) == 5 else (3, 16)
            certify(label, system(counts), dims, bound)


if __name__ == "__main__":
    main()
