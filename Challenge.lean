module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

namespace Mathoverflow428694

universe u

/-- Left multiplication by an element of `X¹ = Option X` (`none` acts as the adjoined identity). -/
def mulOptLeft {X : Type*} [Semigroup X] : Option X → X → X
  | none, x => x
  | some a, x => a * x

/-- Right multiplication by an element of `X¹ = Option X` (`none` acts as the adjoined identity). -/
def mulOptRight {X : Type*} [Semigroup X] : X → Option X → X
  | x, none => x
  | x, some a => x * a

/-- The polynomial map `x ↦ a₀ x a₁ x ... x aₙ` on a semigroup `X` for `a₀, a₁, ..., aₙ ∈ X¹`
(`n ≥ 1`). -/
def polyMap {X : Type*} [Semigroup X] (a₀ a₁ : Option X) : List (Option X) → X → X
  | [], x => mulOptRight (mulOptLeft a₀ x) a₁
  | a :: as, x => polyMap (some (mulOptRight (mulOptLeft a₀ x) a₁)) a as x

/-- A semigroup with a topology is polytopological if every polynomial map
`x ↦ a₀ x a₁ x ... x aₙ` (`n ≥ 1`, `aᵢ ∈ X¹`) is continuous. -/
def IsPolytopologicalSemigroup (X : Type*) [Semigroup X] [TopologicalSpace X] : Prop :=
  ∀ (a₀ a₁ : Option X) (as : List (Option X)), Continuous (polyMap a₀ a₁ as)

/-- A nonempty two-sided ideal of a semigroup `X`. -/
def IsTwoSidedIdeal {X : Type*} [Semigroup X] (I : Set X) : Prop :=
  I.Nonempty ∧ ∀ x ∈ I, ∀ y : X, x * y ∈ I ∧ y * x ∈ I

/-- `K` is the minimal (least) nonempty two-sided ideal of `X`. -/
def IsMinimalIdeal {X : Type*} [Semigroup X] (K : Set X) : Prop :=
  IsTwoSidedIdeal K ∧ ∀ I : Set X, IsTwoSidedIdeal I → K ⊆ I

/-- Universe-polymorphic disproof of MathOverflow 428694: in every universe `u`, there exists a
nonempty compact Hausdorff polytopological semigroup whose minimal two-sided ideal is not closed. -/
theorem mathoverflow_428694 :
    ¬ (∀ (X : Type u) [Semigroup X] [TopologicalSpace X] [CompactSpace X] [T2Space X]
        [Nonempty X],
        IsPolytopologicalSemigroup X →
        ∀ K : Set X, IsMinimalIdeal K → IsClosed K) := by
  sorry

/-- Sharp positive dichotomy: if `X` is a nonempty compact Hausdorff polytopological semigroup
whose minimal two-sided ideal `K` contains an idempotent `e` with finite corner
`{e * x * e | x ∈ X}`, then `K` is closed in `X`. -/
theorem isClosed_minimalIdeal_of_finite_corner (X : Type u) [Semigroup X] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] (hpoly : IsPolytopologicalSemigroup X)
    (K : Set X) (hK : IsMinimalIdeal K) {e : X} (heK : e ∈ K) (he : e * e = e)
    (hfin : (Set.range fun x : X => e * x * e).Finite) :
    IsClosed K := by
  sorry

/-- Corollary (explaining why Berglund–Junghenn–Milnes Example 5.5 cannot be polytopological): if
every element of the minimal ideal `K` of a nonempty compact Hausdorff polytopological semigroup
`X` is idempotent, then `K` is closed in `X`. -/
theorem isClosed_minimalIdeal_of_idempotent (X : Type u) [Semigroup X] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] (hpoly : IsPolytopologicalSemigroup X)
    (K : Set X) (hK : IsMinimalIdeal K) (hidem : ∀ k ∈ K, k * k = k) :
    IsClosed K := by
  sorry

end Mathoverflow428694
