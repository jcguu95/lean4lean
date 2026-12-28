# A candidate counterexample to `VEnv.IsDefEqU.weakN_iff`

**DO NOT MERGE.** This experiment records the candidate from issue #50 against Lean4Lean revision `d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436`. The candidate concerns strengthening in the restricted signature below. The upper equality is established in the candidate environment. A complete refutation needs the lower nonderivability argument and an admissibility witness for the original `VEnv.WF`. Contribution aided by Muse Spark and Codex. [Issue #50](https://github.com/digama0/lean4lean/issues/50) · [Pinned theorem](https://github.com/digama0/lean4lean/blob/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436/Lean4Lean/Theory/Typing/UniqueTyping.lean#L171)

## The strengthening instance

Take `U = 0`, `n = 1`, and `k = 0`. Let `C : Type`, `F : C → Type`, `c : C`, `P : F c → Prop`, and `a, b : F c → F c`. The indexed families `I, J : (n : C) → F n → F n → Prop` each have a single constructor with fields `x : F c` and `h : P x`. Their results are `I c x (a x)` and `J c x (b x)`, respectively. The proposed environment contains the six base constants, the two families, their constructors and recursors, and the two ι equations.

In binder order, take `Γ = (K : (x : F c) → P x → Type, v : F c, p : I c v (a v), r : J c v (b v))`. The endpoints `Sᵢ` and `Sⱼ` are `I.rec K p` and `J.rec K r` with constant motive `Type` and with the indices supplied. Both endpoints have type `Sort 1`, so the recursor's elimination level is `2`. Put `Γ⁺ = P v :: Γ` with fresh binder `q` and take `W = Ctx.LiftN.one`. Both lifted endpoints avoid the new de Bruijn index `#0`. [Context lift](https://github.com/digama0/lean4lean/blob/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436/Lean4Lean/Theory/Typing/Lemmas.lean#L8)

In `Γ⁺`, `proofIrrel` equates `p` with `I.mk v q` and `r` with `J.mk v q` at their respective proposition types. After application congruence and the two ι computations, the endpoints meet at the very same term.

> `lift(Sᵢ) ≡ I.rec K (I.mk v q) ≡ K v q ≡ J.rec K (J.mk v q) ≡ lift(Sⱼ)`

The Python reproducer implements de Bruijn lifting and capture-avoiding instantiation. It applies each side of each closed ι equation to the motive, branch, `v`, and `q`, and checks the resulting terms after four β contractions. [Equality rules](https://github.com/digama0/lean4lean/blob/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436/Lean4Lean/Theory/Typing/Basic.lean#L18)

## The separating assignment in `Γ`

Interpret `C` as a one-object groupoid with arrow group `ℤ/3`. Its family `F` is the discrete three-point fiber on which each arrow acts by translation. On the fixed fiber at `c`, take `P = (true, true, false)`, `a = (0, 2, 2)`, and `b = (1, 1, 2)`. The pullback along the closed point `c` permits these assignments on the discrete fiber. The indexed propositions range over the varying base in `C`. Their truth sets must therefore be closed under simultaneous translation of the two indices.

For `I` the two constructor pairs are `(0,0)` and `(1,2)`. For `J` they are `(0,1)` and `(1,1)`. In each family the constructor pairs lie in disjoint orbits. Each point `x` of a true orbit has a unique constructor origin `o(x)` and a unique translation `τₓ` from that constructor pair to `x`. Interpret true proof fibers as the terminal groupoid and false fibers as empty.

For a motive `M` over the proof-index groupoid and a branch section `d`, extend the branch by `R(γ,x) = M(idγ,τₓ)(d(γ,o(x)))`. The origin stays fixed along an index arrow `h : x → y`. The square `h ∘ τₓ = τᵧ` gives the source of the transported arrow of the section. At each constructor `τ` is the identity, so this extension restricts strictly to the branch, on both objects and arrows. The same formulas commute with reindexing in the external context `γ`. The script checks the finite orbit and arrow calculations in this construction.

At `v = 2`, both major premises are true at `(2,2)`. The origin for `I` is `0`, reached from `(0,0)` by `+2`. The origin for `J` is `1`, reached from `(1,1)` by `+1`. Choose `K 0 ⋆ = Empty` and `K 1 ⋆ = Unit`. Transport for the constant motive is the identity, so `Sᵢ` evaluates to `Empty` and `Sⱼ` to `Unit`. Meanwhile `P 2` is empty, so this point of `Γ` has no lift to `Γ⁺`. At `v = 0` and `v = 1`, where `q` exists, both recursors use the same origin `v` as required by the upper equality.

## Lean proof obligations

The semantic separation refutes the lower equality once arbitrary derivations in the restricted environment have a sound interpretation. `IsDefEqU` hides an existential classifier. A direct proof must therefore cover arbitrary classifiers and derivations, including conversion, agreement of independently read middle terms in `trans`, substitution in `beta` and `appDF`, proof-irrelevant products, and the actual registered ι equations. A reduction in the certified candidate environment takes a shorter route. It turns any lower equality into a source inhabitant `Γ ⊢ q : P v`. Soundly interpreting that arbitrary source derivation at the separating point would yield an element of `P 2`.

The environment obligation is independent. The pinned `VDecl.WF.induct` requires both `VInductDecl.WF` and a successful `VEnv.addInduct` returning precisely the environment with the intended constants and equations. The pinned definitions are admitted. The original `VEnv.WF` witness must be checked against their implementation. The restricted signature matters, since the issue also gives a derivation using `Eq` in a larger environment. [Inductive definitions](https://github.com/digama0/lean4lean/blob/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436/Lean4Lean/Theory/Inductive.lean#L5) · [Environment rule](https://github.com/digama0/lean4lean/blob/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436/Lean4Lean/Theory/Typing/Env.lean#L43) · [Larger signature](https://github.com/digama0/lean4lean/issues/50#issuecomment-5995274820)

### First Lean lemmas

`CounterexampleCore.lean` formalizes the same finite orbit data as the Python experiment. It proves that each family has at most one witness of a constructor origin, including the translation. With an inhabitant of `P v`, the two readings agree for an arbitrary branch `K`. The checked lower witnesses give distinct output types and no lift of the separating point. [Lean source](CounterexampleCore.lean)

The file also starts the semantic proof for propositional products. It defines truth by quantifying over all objects in a fiber. A transport with a right inverse on objects that preserves the body proposition preserves the product proposition, and the construction commutes with reindexing. This formulation can use arbitrary fibers. The remaining connection is to construct the reading of every source derivation of `P v` at the lower assignment. `refute_lower_of_reading` records the exact final use of such a reading.

## Reproduce

Run from the directory containing this note. The Python script uses only the standard library and requires assertions to be enabled.

```sh
python3 -I weakn_proof_shape.py
```

The separating line is `v=2: P(v)=False, I origin=0, J origin=1, groupoid sizes=0/1`.

The optional source check compares all thirteen `IsDefEq` constructors and the original theorem and `WF` premises. Set `lean4lean_checkout` to a separate checkout containing the pinned commit and run the following commands from this note's directory.

```sh
sources=$(mktemp -d)
pinned=d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436
for path in Typing/Basic Typing/UniqueTyping Typing/Lemmas Typing/Env Inductive; do
  git -C "$lean4lean_checkout" show "$pinned:Lean4Lean/Theory/$path.lean" > "$sources/${path##*/}.lean"
done
python3 -I weakn_proof_shape.py --lean-source "$sources"
```

The standalone Lean file was checked with Lean `4.38.0-rc2` (`f0762daa887268d43a6198ba4c4eed7f8e3ad59b`) using its bundled library. This check covers the standalone file. The upstream source pin above identifies the target judgment for the eventual integration.

```sh
lean CounterexampleCore.lean
```

The axiom reports for the listed lemmas use only `propext`, `Classical.choice`, and `Quot.sound`.
