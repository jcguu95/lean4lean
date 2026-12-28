"""Executable calculations for the candidate in digama0/lean4lean issue #50."""

import argparse
import re
from dataclasses import dataclass
from hashlib import sha256
from itertools import product
from pathlib import Path


# The indices below are de Bruijn indices, with the newest binder first.
def var(index):
    return ("bvar", index)


def const(name, *levels):
    return ("const", name, levels)


def app(function, *arguments):
    for argument in arguments:
        function = ("app", function, argument)
    return function


def lift(term, cutoff=0):
    """VExpr.liftN for one inserted binder."""
    tag, *args = term
    if tag == "bvar":
        (index,) = args
        return var(index + int(index >= cutoff))
    if tag in ("const", "sort"):
        return term
    if tag == "app":
        function, argument = args
        return app(lift(function, cutoff), lift(argument, cutoff))
    if tag in ("lam", "forallE"):
        domain, body = args
        return (tag, lift(domain, cutoff), lift(body, cutoff + 1))
    raise ValueError(tag)


def motive_telescope(name, binder, result):
    fibre = app(const("F"), var(0))
    proof = app(const(name), var(2), var(1), var(0))
    return (binder, const("C"), (binder, fibre, (binder, lift(fibre), (binder, proof, result))))


def recursor(name, last_index, context, major):
    k, v = (var(context.index(key)) for key in ("K", "v"))
    # The motive returns Type (= Sort 1), so the recursor is at level 2.
    motive = motive_telescope(name, "lam", ("sort", 1))
    return app(const(f"{name}.rec", 2), motive, k, const("c"), v,
               app(const(last_index), v), major)


def instantiate(term, argument, depth=0):
    """Substitution for the binder just outside the term."""
    tag, *args = term
    if tag == "bvar":
        (index,) = args
        if index == depth:
            for _ in range(depth):
                argument = lift(argument)
            return argument
        return var(index - int(index > depth))
    if tag in ("const", "sort"):
        return term
    if tag == "app":
        function, arg = args
        return app(instantiate(function, argument, depth), instantiate(arg, argument, depth))
    if tag in ("lam", "forallE"):
        domain, body = args
        return (tag, instantiate(domain, argument, depth), instantiate(body, argument, depth + 1))
    raise ValueError(tag)


def stored_iota(name, last_index):
    """The two sides of WeakNStock.storedRule after universe instantiation at 2."""
    c = const("c")
    fibre = app(const("F"), c)
    proof_type = app(const("P"), var(0))
    v, q = var(1), var(0)
    tail = app(const(last_index), v)
    major = app(const(f"{name}.mk"), v, q)
    telescope = (
        motive_telescope(name, "forallE", ("sort", 2)),
        ("forallE", fibre, ("forallE", proof_type, app(var(2), c, v, tail, major))),
        fibre,
        proof_type,
    )
    lhs = app(const(f"{name}.rec", 2), var(3), var(2), c, v, tail, major)
    rhs = app(var(2), v, q)
    for domain in reversed(telescope):
        lhs, rhs = ("lam", domain, lhs), ("lam", domain, rhs)
    return lhs, rhs


def free_indices(term, depth=0):
    tag, *args = term
    if tag == "bvar":
        (index,) = args
        return {index - depth} if index >= depth else set()
    if tag in ("const", "sort"):
        return set()
    if tag == "app":
        function, argument = args
        return free_indices(function, depth) | free_indices(argument, depth)
    if tag in ("lam", "forallE"):
        domain, body = args
        return free_indices(domain, depth) | free_indices(body, depth + 1)
    raise ValueError(tag)


def check_lift_and_chain():
    gamma = ("r", "p", "v", "K")
    gamma_plus = ("q",) + gamma
    k, v, q = (var(gamma_plus.index(key)) for key in ("K", "v", "q"))
    shared_branch = app(k, v, q)
    branch_results = []
    for name, last_index, key in (("I", "a", "p"), ("J", "b", "r")):
        small = recursor(name, last_index, gamma, var(gamma.index(key)))
        big = recursor(name, last_index, gamma_plus, var(gamma_plus.index(key)))
        constructor = app(const(f"{name}.mk"), v, q)
        reduct = recursor(name, last_index, gamma_plus, constructor)
        assert lift(small) == big
        assert free_indices(big) == {gamma_plus.index(key), 3, 4}
        assert free_indices(constructor) == {0, 3}
        # appDF changes just the major. Then apply the closed ι rule to
        # the motive, method, and constructor fields and contract four β steps.
        assert reduct[1] == big[1]
        assert reduct[2] == constructor
        motive, method, base, rec_index, tail_index, _ = unfold_application(reduct)[1]
        _, (field, proof) = unfold_application(constructor)
        assert not free_indices(motive)
        assert base == const("c") and rec_index == field
        assert tail_index == app(const(last_index), field)
        lhs, rhs = stored_iota(name, last_index)
        assert not (free_indices(lhs) | free_indices(rhs))
        for argument in (motive, method, field, proof):
            assert lhs[0] == rhs[0] == "lam"
            lhs = instantiate(lhs[2], argument)
            rhs = instantiate(rhs[2], argument)
        assert lhs == reduct
        branch_results.append(rhs)
    assert branch_results == [shared_branch, shared_branch]
    print("Γ newest first: r=#0, p=#1, v=#2, K=#3")
    print("Γ⁺ newest first: q=#0, r=#1, p=#2, v=#3, K=#4")
    print("Γ⁺: lift(Sᵢ) ≡ I.rec … (I.mk v q) ≡ K v q")
    print("Γ⁺: lift(Sⱼ) ≡ J.rec … (J.mk v q) ≡ K v q")
    print("     proofIrrel + appDF; then extra, application and 4 β steps per ι side")


def unfold_application(term):
    arguments = []
    while term[0] == "app":
        _, term, argument = term
        arguments.append(argument)
    return term, tuple(reversed(arguments))


POINTS = range(3)
P = (True, True, False)
A = (0, 2, 2)
B = (1, 1, 2)
WITNESSES = tuple(v for v in POINTS if P[v])


def shift(point, amount):
    return tuple((coordinate + amount) % 3 for coordinate in point)


@dataclass(frozen=True)
class Arrow:
    source: tuple
    offset: int

    @property
    def target(self):
        return shift(self.source, self.offset)

    def then(self, after):
        assert self.target == after.source
        return Arrow(self.source, (self.offset + after.offset) % 3)


def orbit_arrow(source, target):
    (offset,) = (k for k in POINTS if shift(source, k) == target)
    return Arrow(source, offset)


class SingletonRecursor:
    def __init__(self, last_index):
        self.origin = {}
        self.constructor = {}
        for v in WITNESSES:
            point = (v, last_index[v])
            self.constructor[v] = point
            for offset in POINTS:
                target = shift(point, offset)
                assert target not in self.origin, (point, target, self.origin)
                self.origin[target] = v

    def transport(self, target):
        """τₓ : i(r(x)) → x in the proof-index groupoid."""
        return orbit_arrow(self.constructor[self.origin[target]], target)

    def extend(self, method, act, target):
        return act(self.transport(target), method(self.origin[target]))

    def check_transport(self):
        # The origin functor takes each arrow to an identity. At each
        # constructor, both the object and the arrow clause of ι are strict.
        for v in WITNESSES:
            point = self.constructor[v]
            assert self.origin[point] == v
            identity = Arrow(point, 0)
            assert self.transport(point) == identity
            assert transport_square(self.transport(point), identity, identity) == (
                (("k",), identity), (("k",), identity)
            )

        for source, offset in product(self.origin, POINTS):
            arrow = Arrow(source, offset)
            target = arrow.target
            assert self.origin[source] == self.origin[target]
            before, after = self.transport(source), self.transport(target)
            left, right = transport_square(before, arrow, after)
            assert left == right
            for next_offset in POINTS:
                next_arrow = Arrow(target, next_offset)
                assert left[1].then(next_arrow) == before.then(arrow.then(next_arrow))

        # The proof family is closed under all three index transports.
        for source, offset in product(product(POINTS, repeat=2), POINTS):
            assert (source in self.origin) == (shift(source, offset) in self.origin)


def transport_square(before, index_arrow, after):
    # The ambient arrow k is a variable. Product composition concatenates
    # ambient words and composes the arrows in the finite index groupoid.
    top = ((), before)
    right = (("k",), index_arrow)
    left = (("k",), Arrow(after.source, 0))
    bottom = ((), after)
    return ((top[0] + right[0], top[1].then(right[1])),
            (left[0] + bottom[0], left[1].then(bottom[1])))


def check_groupoid():
    rec_i, rec_j = SingletonRecursor(A), SingletonRecursor(B)
    for name, rec in (("I", rec_i), ("J", rec_j)):
        rec.check_transport()
        for v, point in rec.constructor.items():
            print(f"{name}: {point} → orbit {tuple(shift(point, k) for k in POINTS)}")

    # The following motive is constant at the universe of small groupoids,
    # with identity transport. Its branch picks two different groupoids.
    branch = {0: frozenset(), 1: frozenset({"⋆"})}

    def constant_transport(_arrow, value):
        return value

    for v in POINTS:
        index_i, index_j = (v, A[v]), (v, B[v])
        assert index_i in rec_i.origin and index_j in rec_j.origin
        value_i = rec_i.extend(branch.__getitem__, constant_transport, index_i)
        value_j = rec_j.extend(branch.__getitem__, constant_transport, index_j)
        if P[v]:
            assert value_i == branch[v] == value_j
        else:
            assert rec_i.origin[index_i] == 0 and rec_j.origin[index_j] == 1
            assert (len(value_i), len(value_j)) == (0, 1)
        print(f"v={v}: P(v)={P[v]}, I origin={rec_i.origin[index_i]}, "
              f"J origin={rec_j.origin[index_j]}, groupoid sizes={len(value_i)}/{len(value_j)}")


RULE_OBLIGATIONS = {
    "bvar": "context projection and its lifted classifier",
    "symm": "symmetry of equality of sections",
    "trans": "agreement of the two readings of the middle term",
    "sortDF": "equal evaluated levels use the same universe code",
    "constDF": "constant sections at equal level assignments agree",
    "appDF": "Π evaluation, with strict substitution in the codomain",
    "lamDF": "curry a section after the domain codes agree strictly",
    "forallEDF": "form Π over a common domain and a common family",
    "defeqDF": "equal universe codes decode to the same type family",
    "beta": "uncurry after substitution and compare the resulting term readings",
    "eta": "curry of evaluation is the original section, also for Prop",
    "proofIrrel": "an inhabited Prop decodes to the canonical terminal groupoid",
    "extra": "exact environment equations, ι at all universe assignments",
}

SOURCE_DIGESTS = {
    "Basic": "97eeaafbae07435d3a3d2cedffe04ca8aa37ac8ab812040aa6557cead97ca6be",
    "UniqueTyping": "eed6bfcfda505919d99adab6c4d7006cf6be497ffe0283d3632c5c9590089355",
    "Lemmas": "6c380e114e2c3fce78209393b384ba683206557ac65078d8b6b14c9a650c92ed",
    "Env": "b79aa5e1a5c670d2e0851e3e5ef44b62735043546573ac26fa6749c0ce50526d",
    "Inductive": "146add5b5904a3c0d47346be5784845c439573455b3d071147f315d05b54ca01",
}


def check_source(source):
    files = {}
    for stem, digest in SOURCE_DIGESTS.items():
        path = source / f"{stem}.lean"
        data = path.read_bytes()
        assert sha256(data).hexdigest() == digest, path
        files[stem] = data.decode("utf-8")
    basic = files["Basic"]
    start = basic.index("inductive IsDefEq :")
    stop = basic.index("\n\nend", start)
    rules = re.findall(r"^  \| (\w+) :", basic[start:stop], re.MULTILINE)
    assert rules == list(RULE_OBLIGATIONS), rules
    assert "∃ A, env.IsDefEq U Γ e₁ e₂ A" in basic
    unique = files["UniqueTyping"]
    assert "\n".join((
        "variable! (henv : VEnv.WF env) (hΓ : OnCtx Γ' (env.IsType U)) in",
        "theorem IsDefEqU.weakN_iff (W : Ctx.LiftN n k Γ Γ') :",
        "    env.IsDefEqU U Γ' (e1.liftN n k) (e2.liftN n k) ↔ env.IsDefEqU U Γ e1 e2 := by",
    )) in unique
    lemma_source = files["Lemmas"]
    assert "Ctx.LiftN 1 0 Γ (A::Γ) := .zero [_]" in lemma_source
    env_source = files["Env"]
    assert "decl.WF env →\n    env.addInduct decl = some env'" in env_source
    inductive = files["Inductive"]
    assert "(decl : VInductDecl) : Prop := sorry" in inductive
    assert "(decl : VInductDecl) : Option VEnv := sorry" in inductive
    print(f"Pinned source comparison: {len(rules)} IsDefEq constructors, theorem and WF premises")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-source", type=Path,
                        help="directory containing the five pinned Lean source files")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with Python assertions enabled")
    if args.lean_source:
        check_source(args.lean_source)
    check_lift_and_chain()
    check_groupoid()
    print("\nSemantic soundness obligations (pinned IsDefEq):")
    for rule, obligation in RULE_OBLIGATIONS.items():
        print(f"  {rule:<11} {obligation}")
    print("\nTo conclude: build the original WF witness and prove full derivation soundness.")


if __name__ == "__main__":
    main()
