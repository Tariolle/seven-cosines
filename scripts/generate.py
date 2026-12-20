"""Generate the characteristic two combinations, independent check by Lean."""

from itertools import product

from certificate import P, mixed, monomials, system


def combination(equations, dims, bound):
    generators, targets = equations
    columns = {m: 1 << i for i, m in enumerate(monomials(bound, dims))}
    pivots = {}
    basis = []

    def vector(f, shift=(0, 0, 0, 0)):
        i, j, k, h = shift
        return sum(columns[a + i, b + j, c + k, d + h] for a, b, c, d in f)

    def reduce_row(v, witness):
        while v:
            j = v.bit_length() - 1
            if j not in pivots:
                break
            v ^= pivots[j][0]
            witness ^= pivots[j][1]
        return v, witness

    for idx, f in enumerate(generators):
        for shift in monomials(bound - f.degree(), dims):
            row, bits = reduce_row(vector(f, shift), 1 << len(basis))
            if row:
                basis.append((idx, shift))
                pivots[row.bit_length() - 1] = (row, bits)
    for target in targets:
        row, bits = reduce_row(vector(target), 0)
        if row:
            raise ArithmeticError("failed")
        res = [P() for _ in generators]
        for j, (idx, shift) in enumerate(basis):
            if bits >> j & 1:
                res[idx] += P([shift])
        yield res


def runs():
    yield "HT", mixed(), 4, 15
    for counts in product(range(3), repeat=4):
        if sum(counts) in (5, 6):
            yield (
                "TT" + "".join(map(str, counts)),
                system(counts),
                *((2, 20) if sum(counts) == 5 else (3, 16)),
            )


def fmt(f):
    return "[" + ",".join("(" + ",".join(map(str, m)) + ")" for m in sorted(f)) + "]"


def emit(lab, eq, d, b):
    gen, targets = eq
    variables = " ".join(["r", "s", "l", "u"][:d])
    args = variables + " 0" * (4 - d)
    gs = "".join(f"def {lab}g{i} : P := {fmt(g)}\n" for i, g in enumerate(gen))
    gs += "".join(f"def {lab}t{i} : P := {fmt(g)}\n" for i, g in enumerate(targets))
    intro = " ".join(f"(h{i} : ev {args} {lab}g{i} = 0)" for i, g in enumerate(gen))
    proof = f"theorem cert{lab} ({variables} : E)\n    {intro} :\n    "
    proof += " ∧ ".join(f"ev {args} {lab}t{i} = 0" for i in range(len(targets))) + " := by\n"
    if len(targets) > 1:
        proof += "  refine ⟨?_,?_,?_⟩\n"
    for k, row in enumerate(combination(eq, d, b)):
        expr = ",\n    ".join("(" + fmt(c) + f", {lab}g{i})" for i, c in enumerate(row) if c)
        gs += f"def {lab}w{k} : List (P × P) := [\n    {expr}]\n"
        proof += f"  · apply check {args} _ {lab}w{k}\n"
        proof += f"    · intro q hq; simp only [{lab}w{k}, List.mem_cons, List.not_mem_nil, or_false] at hq\n"
        proof += "      rcases hq with " + "|".join("rfl" for c in row if c) + " <;> assumption\n"
        proof += "    · decide +kernel\n"
    proof += f"#print axioms cert{lab}\n"
    return gs + proof


def make(path, items):
    with open(path, "w", encoding="utf8") as f:
        f.write("""module

public import Sept.Checker

@[expose] public section

set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
namespace Sept
open Check
variable {E : Type} [Field E] [CharP E 2]
""")
        f.writelines(emit(*item) for item in items)
        f.write("end Sept\n")


if __name__ == "__main__":
    make("Sept/HTCheck.lean", [next(runs())])
    for k in range(4):
        make(f"Sept/TTCheck{k}.lean", list(runs())[1 + k :: 4])
