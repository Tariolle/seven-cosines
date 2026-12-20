"""Exact Fourier counts in Q(zeta_60). Run with Python 3 and SymPy."""

from collections import defaultdict
from itertools import combinations
from math import gcd

from sympy import cyclotomic_poly, rem, symbols


def check():
    x = symbols("x")
    f = cyclotomic_poly(60, x)
    traces = [rem(x**i + x ** ((-i) % 60), f, x) for i in range(60)]
    phi = traces[6]  # 2 cos(pi/5)
    if rem(phi**2 - phi - 1, f, x) != 0:
        raise ValueError("Invalid golden ratio")

    for label, t in [("1", 1), ("phi", phi), ("1/phi", phi - 1)]:
        modes = defaultdict(list)
        for i, trace in enumerate(traces):
            term = rem(t * trace, f, x)
            for j, other in enumerate(traces):
                modes[term + other].append((i, j))
        del modes[0]
        peak = max(map(len, modes.values()))
        expected = 24 if t == 1 else 26
        values = {phi, -phi, phi - 1, 1 - phi} if t == 1 else {1, -1, t, -t}
        if peak != expected or {v for v in modes if len(modes[v]) == peak} != values:
            raise ValueError((label, peak))
        print(f"t = {label}: maximum {peak} at four nonzero eigenvalues")
        if t == 1:
            continue
        for name, value in [("1", 1), ("-1", -1), ("t", t), ("-t", -t)]:
            pairs = modes[value]
            # Full rank mod each prime dividing 60 implies generation mod 60.
            minors = [i * l - j * k for (i, j), (k, l) in combinations(pairs, 2)]
            reps = [(i, j) for i, j in pairs if i <= 30 and j <= 30]
            if gcd(60, *minors) != 1 or len(reps) != 7:
                raise ValueError((label, name, reps))
            print(f"  lambda = {name}, full subgroup, representatives {reps}")


if __name__ == "__main__":
    check()
