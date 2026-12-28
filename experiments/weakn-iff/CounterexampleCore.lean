import Lean

/-! The finite orbit model and the pointwise interpretation of propositional Π.
The source typing interpretation is an explicit premise of the final lemma. -/

namespace WeakNLab

universe u v

section PropProduct

/-- A pointwise propositional product over an arbitrary semantic fibre. -/
def propProduct {A : Sort u} (P : A → Prop) : Prop := ∀ a, P a

/-- A fibre transport with an inverse on objects preserves the product's truth. -/
theorem propProduct_transport {A : Sort u} {B : Sort v}
    {P : A → Prop} {Q : B → Prop} (forward : A → B) (back : B → A)
    (rightInv : ∀ b, forward (back b) = b) (preserves : ∀ a, P a ↔ Q (forward a)) :
    propProduct P = propProduct Q := by
  apply propext
  constructor
  · intro all b
    rw [← rightInv b]
    exact (preserves (back b)).mp (all (back b))
  · intro all a
    exact (preserves a).mpr (all (forward a))

/-- Reindexing the input families leaves the pointwise product formula unchanged. -/
theorem propProduct_reindex {Γ : Type u} {Δ : Type v} (σ : Δ → Γ)
    (A : Γ → Sort _) (B : (γ : Γ) → A γ → Prop) (δ : Δ) :
    @propProduct ((fun d => A (σ d)) δ) ((fun d => B (σ d)) δ) =
      propProduct (B (σ δ)) := rfl

end PropProduct

abbrev Point := Fin 3
abbrev Index := Point × Point

abbrev P (x : Point) : Prop := x ≠ 2

def a (x : Point) : Point := if x = 1 then 2 else x
def b (x : Point) : Point := if x = 0 then 1 else x

def translate (t : Point) (x : Index) : Index := (x.1 + t, x.2 + t)

theorem translate_add (s t : Point) (x : Index) :
    translate t (translate s x) = translate (s + t) x := by
  simp only [translate, Prod.mk.injEq]
  constructor <;> apply Fin.ext <;> simp only [Fin.val_add] <;> omega

private theorem translate_injective (x : Index) {s t : Point}
    (same : translate s x = translate t x) : s = t := by
  have first := congrArg (fun index : Index => index.1.val) same
  simp only [translate, Fin.val_add] at first
  have sx : s.val < 3 := s.isLt
  have tx : t.val < 3 := t.isLt
  exact Fin.ext (by omega)

structure Origin (map : Point → Point) (target : Index) where
  point : Point
  proof : P point
  amount : Point
  reaches : translate amount (point, map point) = target

def Origin.transport {map : Point → Point} {target : Index}
    (w : Origin map target) (t : Point) : Origin map (translate t target) where
  point := w.point
  proof := w.proof
  amount := w.amount + t
  reaches := by rw [← translate_add, w.reaches]

def ctorOrigin (map : Point → Point) (x : Point) (h : P x) : Origin map (x, map x) where
  point := x
  proof := h
  amount := 0
  reaches := by simp [translate]

def readOrigin {map : Point → Point} {target : Index}
    (K : (x : Point) → P x → Type u) (w : Origin map target) : Type u :=
  K w.point w.proof

theorem readOrigin_iota (map : Point → Point)
    (K : (x : Point) → P x → Type u) (x : Point) (h : P x) :
    readOrigin K (ctorOrigin map x h) = K x h := rfl

theorem readOrigin_transport {map : Point → Point} {target : Index}
    (K : (x : Point) → P x → Type u) (w : Origin map target) (t : Point) :
    readOrigin K (w.transport t) = readOrigin K w := rfl

def originI (target : Index) : Point := if target.1 = target.2 then 0 else 1
def originJ (target : Index) : Point := if target.1 = target.2 then 1 else 0

private theorem point_cases (x : Point) : x = 0 ∨ x = 1 ∨ x = 2 := by
  have bound : x.val < 3 := x.isLt
  have cases : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
  rcases cases with h | h | h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (Fin.ext h))

private theorem constructor_point_cases {x : Point} (h : P x) : x = 0 ∨ x = 1 := by
  rcases point_cases x with h₀ | h₁ | h₂
  · exact .inl h₀
  · exact .inr h₁
  · exact (h h₂).elim

theorem originI_correct {target : Index} (w : Origin a target) : originI target = w.point := by
  obtain ⟨x, h, t, rfl⟩ := w
  change originI (translate t (x, a x)) = x
  rcases constructor_point_cases h with rfl | rfl <;>
    rcases point_cases t with rfl | rfl | rfl <;> decide

theorem originJ_correct {target : Index} (w : Origin b target) : originJ target = w.point := by
  obtain ⟨x, h, t, rfl⟩ := w
  change originJ (translate t (x, b x)) = x
  rcases constructor_point_cases h with rfl | rfl <;>
    rcases point_cases t with rfl | rfl | rfl <;> decide

theorem Origin.eq_of_point_eq {map : Point → Point} {target : Index}
    (left right : Origin map target) (same : left.point = right.point) : left = right := by
  obtain ⟨x, hx, s, hs⟩ := left
  obtain ⟨y, hy, t, ht⟩ := right
  change x = y at same
  cases same
  have offsets := translate_injective (x, map x) (hs.trans ht.symm)
  cases offsets
  rfl

theorem originI_subsingleton (target : Index) : Subsingleton (Origin a target) :=
  ⟨fun left right => left.eq_of_point_eq right
    ((originI_correct left).symm.trans (originI_correct right))⟩

theorem originJ_subsingleton (target : Index) : Subsingleton (Origin b target) :=
  ⟨fun left right => left.eq_of_point_eq right
    ((originJ_correct left).symm.trans (originJ_correct right))⟩

/-- Any origin choices in the inhabited upper context give the same output. -/
theorem readOrigin_agree_of_proof (K : (x : Point) → P x → Type u)
    {x : Point} (h : P x) (left : Origin a (x, a x)) (right : Origin b (x, b x)) :
    readOrigin K left = readOrigin K right := by
  let cI := ctorOrigin a x h
  let cJ := ctorOrigin b x h
  calc
    readOrigin K left = readOrigin K cI :=
      congrArg (readOrigin K) ((originI_subsingleton _).elim left cI)
    _ = readOrigin K cJ := rfl
    _ = readOrigin K right :=
      congrArg (readOrigin K) ((originJ_subsingleton _).elim cJ right)

def lowerI : Origin a (2, 2) := ⟨0, by decide, 2, by decide⟩
def lowerJ : Origin b (2, 2) := ⟨1, by decide, 1, by decide⟩

def sampleBranch (x : Point) (_ : P x) : Type := if x = 0 then Empty else Unit

theorem lower_outputs_differ : readOrigin sampleBranch lowerI ≠ readOrigin sampleBranch lowerJ := by
  intro equal
  change Empty = Unit at equal
  have impossible : Empty := equal.symm ▸ ()
  exact nomatch impossible

theorem lower_point_does_not_lift : ¬ P 2 := by decide

/-- The target for the future source typing interpretation at `v = 2`. -/
theorem refute_lower_of_reading {LowerEq SourceProof : Prop}
    (extract : LowerEq → SourceProof) (read : SourceProof → P 2) : ¬ LowerEq :=
  fun eq => lower_point_does_not_lift (read (extract eq))

#print axioms propProduct_transport
#print axioms propProduct_reindex
#print axioms Origin.transport
#print axioms readOrigin_iota
#print axioms readOrigin_transport
#print axioms originI_subsingleton
#print axioms originJ_subsingleton
#print axioms readOrigin_agree_of_proof
#print axioms lower_outputs_differ
#print axioms lower_point_does_not_lift
#print axioms refute_lower_of_reading

end WeakNLab
