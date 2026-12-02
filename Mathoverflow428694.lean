module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Instances.Discrete

/-!
# Disproof of MathOverflow 428694: Minimal Ideals of Compact Polytopological Semigroups

Source: https://mathoverflow.net/questions/428694 (Taras Banakh, *"Compactness of the minimal
ideal of a compact Hausdorff polytopological semigroup"*, August 2022)

A semigroup `X` equipped with a topology is *polytopological* if every unary polynomial map
`x ↦ a₀ x a₁ x ⋯ x a_d` (`d ≥ 1`, `a_i ∈ X¹ = X ∪ {1}`) is continuous. Taras Banakh observed that
Example 5.5 of Berglund–Junghenn–Milnes (*Analysis on Semigroups*, 1989) — a compact Hausdorff
semitopological semigroup whose minimal ideal `K = E(S)` is not closed — fails to be
polytopological because `x ↦ x²` is discontinuous, and asked whether the minimal two-sided ideal
of every nonempty compact Hausdorff polytopological semigroup is closed.

## Main Results

1. **Counterexample (`mathoverflow_428694`)**: The answer is **no**.
   Let `G = ∀ m : ℕ, ZMod ((m + 2)!)` with the product of discrete topologies, and form the
   compact Hausdorff rectangular group `M = OnePoint ℕ × G × OnePoint ℕ` with multiplication
   `(a₁, g₁, b₁) * (a₂, g₂, b₂) = (a₁, g₁ + g₂, b₂)`. For each `n : ℕ`, set
   `U_n = {g : G | (∀ m < n, g m = 0) ∧ g n = 1}` and `C_n = {(n : OnePoint ℕ)} × U_n × {n}`.
   Each `C_n` is clopen in `M`, their union `C = ⋃ n, C_n` is open, and `closure C = C ∪ {p₀}`
   where `p₀ = (∞, 0, ∞) ∉ C`. Splitting `p₀` into two points via the closed subspace
   `X = ((M \ C) × {false}) ∪ ((C ∪ {p₀}) × {true}) ⊆ M × Bool` and multiplying through the first
   projection `π : X → M` into `K = X \ {(p₀, true)}` yields a nonempty compact Hausdorff
   (indeed metrizable zero-dimensional) polytopological semigroup whose unique minimal ideal `K`
   is dense and not closed:
   - for any non-identity polynomial `P(x) = a₀ x a₁ x ⋯ x a_d`, if `a₀` or `a_d` lies in `X`,
     then one `OnePoint ℕ` coordinate of `π(P(x))` is constant, so `P ⁻¹' C` is either `∅` or a
     single clopen slice `P ⁻¹' C_{n₀}`;
   - if `a₀ = a_d = none` and `d ≥ 2`, then `π(P(x)) = (α(x), d • γ(x) + c, β(x))`, and
     `d • g + c ∈ U_n` fails for all large `n`: either some coordinate `m₀` has no solution to
     `d * z + c m₀ = 0` (ruling out all `n > m₀`), or every coordinate has `c n = -d * z₀`, in
     which case `d ∣ (n + 2)!` prevents `d * (g n - z₀) = 1` for all `n ≥ d`. Thus `P ⁻¹' C` is
     a finite union of clopen sets, hence clopen.

2. **Sharp finite-subgroup dichotomy (`isClosed_minimalIdeal_of_finite_corner`,
   `isClosed_minimalIdeal_of_idempotent`)**: In any nonempty compact Hausdorff polytopological
   semigroup `X`, if the minimal ideal `K` contains an idempotent `e` whose corner `e X e` is
   finite — in particular whenever every element of `K` is idempotent, as in
   Berglund–Junghenn–Milnes Example 5.5 — then `K` *is* closed (via continuity of `x ↦ x h₀ x`
   for `h₀ = (e z e)⁻¹`). Hence an infinite compact maximal subgroup `G` is strictly necessary.
-/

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


/-! ### Part 1: The profinite abelian group `ProfGroup` and the rectangular base `Base` -/

/-- Modulus `(m + 2)!` at coordinate `m : ℕ`. -/
abbrev modAt (m : ℕ) : ℕ := Nat.factorial (m + 2)

private lemma one_lt_modAt (m : ℕ) : 1 < modAt m := by
  have h2 : 2 ≤ modAt m := by
    calc 2 = Nat.factorial 2 := rfl
      _ ≤ Nat.factorial (m + 2) := Nat.factorial_le (by omega)
  omega

instance instNeZeroModAt (m : ℕ) : NeZero (modAt m) :=
  ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (one_lt_modAt m))⟩

instance instFactOneLtModAt (m : ℕ) : Fact (1 < modAt m) :=
  ⟨one_lt_modAt m⟩

/-- Discrete topological wrapper around `ZMod ((m + 2)!)` so each factor of `ProfGroup` is a
finite discrete compact Hausdorff additive group. -/
abbrev Factor (m : ℕ) : Type := ZMod (modAt m)

instance instTopFactor (m : ℕ) : TopologicalSpace (Factor m) := ⊥

instance instDiscreteFactor (m : ℕ) : DiscreteTopology (Factor m) := ⟨rfl⟩

/-- The compact Hausdorff profinite abelian group `∏_{m : ℕ} ZMod ((m + 2)!)`. -/
abbrev ProfGroup : Type := ∀ m : ℕ, Factor m

/-- The compact Hausdorff base space `OnePoint ℕ × ProfGroup × OnePoint ℕ`. -/
abbrev Base : Type := OnePoint ℕ × ProfGroup × OnePoint ℕ

/-- The distinguished accumulation point `p₀ = (∞, 0, ∞)` of `Base`. -/
def basePt : Base := (OnePoint.infty, 0, OnePoint.infty)

/-- The `n`-th clopen shell `{g ∈ ProfGroup | (∀ m < n, g m = 0) ∧ g n = 1}`. -/
def shell (n : ℕ) : Set ProfGroup :=
  {g | (∀ m < n, g m = 0) ∧ g n = 1}

/-- The `n`-th clopen slice `{(n : OnePoint ℕ)} × shell n × {(n : OnePoint ℕ)}` in `Base`. -/
def slice (n : ℕ) : Set Base :=
  {q | q.1 = (n : OnePoint ℕ) ∧ q.2.1 ∈ shell n ∧ q.2.2 = (n : OnePoint ℕ)}

/-- The open approach set `C = ⋃ n, slice n` in `Base`. -/
def approachSet : Set Base := ⋃ n : ℕ, slice n

private lemma isClopen_singleton_nat (n : ℕ) : IsClopen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) :=
  ⟨isClosed_singleton,
    (OnePoint.isOpen_iff_of_notMem (by simp)).mpr (isOpen_discrete _)⟩

private lemma isClopen_coord_eq (m : ℕ) (v : Factor m) :
    IsClopen ({g : ProfGroup | g m = v} : Set ProfGroup) :=
  ⟨isClosed_eq (continuous_apply m) continuous_const,
    (isOpen_discrete ({v} : Set (Factor m))).preimage (continuous_apply m)⟩

private lemma isClopen_shell (n : ℕ) : IsClopen (shell n) := by
  have heq : shell n =
      (⋂ m ∈ Finset.range n, {g : ProfGroup | g m = 0}) ∩ {g : ProfGroup | g n = 1} := by
    ext g
    simp [shell, Finset.mem_range]
  rw [heq]
  refine IsClopen.inter ?_ (isClopen_coord_eq n 1)
  exact isClopen_biInter_finset fun m _ => isClopen_coord_eq m 0

private lemma isClopen_slice (n : ℕ) : IsClopen (slice n) := by
  have h1 : IsClopen ({q : Base | q.1 = (n : OnePoint ℕ)} : Set Base) :=
    (isClopen_singleton_nat n).preimage continuous_fst
  have h2 : IsClopen ({q : Base | q.2.1 ∈ shell n} : Set Base) :=
    (isClopen_shell n).preimage (continuous_fst.comp continuous_snd)
  have h3 : IsClopen ({q : Base | q.2.2 = (n : OnePoint ℕ)} : Set Base) :=
    (isClopen_singleton_nat n).preimage (continuous_snd.comp continuous_snd)
  exact h1.inter (h2.inter h3)

private lemma isOpen_approachSet : IsOpen approachSet :=
  isOpen_iUnion fun n => (isClopen_slice n).isOpen

private lemma basePt_notMem_approachSet : basePt ∉ approachSet := by
  simp [approachSet, slice, basePt]

private lemma isClosed_approachSet_union_basePt :
    IsClosed (approachSet ∪ {basePt}) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨a, g, b⟩ hq
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, not_or] at hq
  rcases hq with ⟨hnotC, hne0⟩
  cases a using OnePoint.rec with
  | coe n =>
    have hnotS : (↑n, g, b) ∉ slice n := fun hs => hnotC (Set.mem_iUnion.mpr ⟨n, hs⟩)
    let W : Set Base := {q | q.1 = (n : OnePoint ℕ)} \ slice n
    refine ⟨W, ?_, ?_, ⟨rfl, hnotS⟩⟩
    · rintro ⟨a', g', b'⟩ ⟨ha', hns⟩ (hC | h0)
      · rcases Set.mem_iUnion.mp hC with ⟨m, hm⟩
        have hmn : m = n := OnePoint.coe_injective (hm.1.symm.trans ha')
        subst hmn
        exact hns hm
      · have ha0 : a' = OnePoint.infty := congrArg Prod.fst h0
        exact absurd (ha'.symm.trans ha0) (by simp)
    · exact ((isClopen_singleton_nat n).isOpen.preimage continuous_fst).sdiff
        (isClopen_slice n).isClosed
  | infty =>
    cases b using OnePoint.rec with
    | coe n =>
      have hnotS : (OnePoint.infty, g, ↑n) ∉ slice n :=
        fun hs => hnotC (Set.mem_iUnion.mpr ⟨n, hs⟩)
      let W : Set Base := {q | q.2.2 = (n : OnePoint ℕ)} \ slice n
      refine ⟨W, ?_, ?_, ⟨rfl, hnotS⟩⟩
      · rintro ⟨a', g', b'⟩ ⟨hb', hns⟩ (hC | h0)
        · rcases Set.mem_iUnion.mp hC with ⟨m, hm⟩
          have hmn : m = n := OnePoint.coe_injective (hm.2.2.symm.trans hb')
          subst hmn
          exact hns hm
        · have hb0 : b' = OnePoint.infty := congrArg (fun q : Base => q.2.2) h0
          exact absurd (hb'.symm.trans hb0) (by simp)
      · exact ((isClopen_singleton_nat n).isOpen.preimage
          (continuous_snd.comp continuous_snd)).sdiff (isClopen_slice n).isClosed
    | infty =>
      have hgnz : g ≠ 0 := fun hg => hne0 (by simp [basePt, hg])
      obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, g m₀ ≠ 0 := Function.ne_iff.mp hgnz
      let initSet : Set (OnePoint ℕ) :=
        (fun k : ℕ => (k : OnePoint ℕ)) '' (Finset.range (m₀ + 1) : Set ℕ)
      let tailA : Set (OnePoint ℕ) := initSetᶜ
      have htail_open : IsOpen tailA :=
        ((Finset.range (m₀ + 1)).finite_toSet.image
          (fun k : ℕ => (k : OnePoint ℕ))).isClosed.isOpen_compl
      let W : Set Base := {q | q.1 ∈ tailA} ∩ {q | q.2.1 m₀ = g m₀}
      refine ⟨W, ?_, ?_, ?_⟩
      · rintro ⟨a', g', b'⟩ ⟨ha', hg'⟩ (hC | h0)
        · rcases Set.mem_iUnion.mp hC with ⟨n, hn1, hn2, _⟩
          by_cases hle : n < m₀ + 1
          · refine ha' ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hle), hn1.symm⟩
          · have hlt : m₀ < n := by omega
            have h0m : g' m₀ = 0 := hn2.1 m₀ hlt
            exact hm₀ (hg'.symm.trans h0m)
        · have hg0 : g' m₀ = 0 := by
            have := congrArg (fun q : Base => q.2.1 m₀) h0
            simpa [basePt] using this
          exact hm₀ (hg'.symm.trans hg0)
      · exact (htail_open.preimage continuous_fst).inter
          ((isClopen_coord_eq m₀ (g m₀)).isOpen.preimage (continuous_fst.comp continuous_snd))
      · refine ⟨?_, rfl⟩
        simp [tailA, initSet]

/-- Standard witness `witnessBase n = (n, e_n, n) ∈ slice n` converging to `basePt`. -/
private def witnessBase (n : ℕ) : Base :=
  ((n : OnePoint ℕ), (fun m => if m = n then 1 else 0), (n : OnePoint ℕ))

private lemma witnessBase_mem_slice (n : ℕ) : witnessBase n ∈ slice n := by
  refine ⟨rfl, ⟨fun m hm => ?_, ?_⟩, rfl⟩
  · have hne : m ≠ n := Nat.ne_of_lt hm
    simp [witnessBase, hne]
  · simp [witnessBase]

private lemma exists_witnessBase_mem {V : Set Base} (hV : IsOpen V) (h0 : basePt ∈ V) :
    ∃ n : ℕ, witnessBase n ∈ V := by
  rw [isOpen_prod_iff] at hV
  obtain ⟨U₁, U₂₃, hU₁, hU₂₃, h0₁, h0₂₃, hsub₁⟩ :=
    hV OnePoint.infty (0, OnePoint.infty) h0
  rw [isOpen_prod_iff] at hU₂₃
  obtain ⟨U₂, U₃, hU₂, hU₃, h0₂, h0₃, hsub₂⟩ := hU₂₃ 0 OnePoint.infty h0₂₃
  rw [isOpen_pi_iff] at hU₂
  obtain ⟨I, t, ht, hsubG⟩ := hU₂ 0 h0₂
  have hfin₁ : ((fun k : ℕ => (k : OnePoint ℕ)) ⁻¹' U₁ : Set ℕ)ᶜ.Finite :=
    ((OnePoint.isOpen_iff_of_mem h0₁).mp hU₁).2.finite_of_discrete
  have hfin₃ : ((fun k : ℕ => (k : OnePoint ℕ)) ⁻¹' U₃ : Set ℕ)ᶜ.Finite :=
    ((OnePoint.isOpen_iff_of_mem h0₃).mp hU₃).2.finite_of_discrete
  obtain ⟨N₁, hN₁⟩ := hfin₁.bddAbove
  obtain ⟨N₃, hN₃⟩ := hfin₃.bddAbove
  let n : ℕ := max (max (N₁ + 1) (N₃ + 1)) (I.sup id + 1)
  refine ⟨n, hsub₁ ⟨?_, hsub₂ ⟨?_, ?_⟩⟩⟩
  · by_contra hn
    have : n ≤ N₁ := hN₁ hn
    omega
  · refine hsubG fun m hm => ?_
    have hle : m ≤ I.sup id := Finset.le_sup (f := id) hm
    have hne : m ≠ n := by omega
    simpa [witnessBase, hne] using (ht m hm).2
  · by_contra hn
    have : n ≤ N₃ := hN₃ hn
    omega

/-! ### Part 2: The compact Hausdorff polytopological semigroup `CounterSemigroup` -/

private instance instT2OnePointNat : T2Space (OnePoint ℕ) :=
  ⟨fun x y hxy => by
    cases x using OnePoint.rec with
    | coe m =>
      refine ⟨{(m : OnePoint ℕ)}, {(m : OnePoint ℕ)}ᶜ,
        (isClopen_singleton_nat m).isOpen, (isClopen_singleton_nat m).isClosed.isOpen_compl,
        rfl, fun h => hxy h.symm, disjoint_compl_right⟩
    | infty =>
      cases y using OnePoint.rec with
      | infty => exact absurd rfl hxy
      | coe n =>
        refine ⟨{(n : OnePoint ℕ)}ᶜ, {(n : OnePoint ℕ)},
          (isClopen_singleton_nat n).isClosed.isOpen_compl, (isClopen_singleton_nat n).isOpen,
          fun h => hxy h, rfl, disjoint_compl_left⟩⟩

/-- Closed subset `((Base \ C) × {false}) ∪ ((C ∪ {p₀}) × {true})` of `Base × Bool`. -/
def carrierSet : Set (Base × Bool) :=
  approachSetᶜ ×ˢ ({false} : Set Bool) ∪ (approachSet ∪ {basePt}) ×ˢ ({true} : Set Bool)

private lemma isClosed_carrierSet : IsClosed carrierSet :=
  (isOpen_approachSet.isClosed_compl.prod isClosed_singleton).union
    (isClosed_approachSet_union_basePt.prod isClosed_singleton)

/-- The counterexample space `X`: a compact Hausdorff space obtained by splitting `basePt`. -/
abbrev CounterSemigroup : Type := carrierSet

instance instCompactCounterSemigroup : CompactSpace CounterSemigroup :=
  isCompact_iff_compactSpace.mp isClosed_carrierSet.isCompact

/-- The unique point `zStar = (basePt, true)` lying outside the minimal ideal. -/
def zStar : CounterSemigroup :=
  ⟨(basePt, true), Or.inr ⟨Or.inr rfl, rfl⟩⟩

instance instNonemptyCounterSemigroup : Nonempty CounterSemigroup := ⟨zStar⟩

/-- First projection `π : CounterSemigroup → Base`. -/
def proj (x : CounterSemigroup) : Base := x.1.1

private lemma continuous_proj : Continuous proj :=
  continuous_fst.comp continuous_subtype_val

/-- Canonical injection `emb : Base → CounterSemigroup` onto `K = {x | x ≠ zStar}`. -/
noncomputable def emb (q : Base) : CounterSemigroup := by
  classical
  exact if h : q ∈ approachSet then
    ⟨(q, true), Or.inr ⟨Or.inl h, rfl⟩⟩
  else
    ⟨(q, false), Or.inl ⟨h, rfl⟩⟩

@[simp]
private lemma proj_emb (q : Base) : proj (emb q) = q := by
  classical
  dsimp only [emb, proj]
  split_ifs <;> rfl

private lemma emb_ne_zStar (q : Base) : emb q ≠ zStar := by
  classical
  dsimp only [emb, zStar]
  split_ifs with h
  · intro heq
    have hq : q = basePt := congrArg (fun x : CounterSemigroup => x.1.1) heq
    exact basePt_notMem_approachSet (hq ▸ h)
  · intro heq
    have hb : false = true := congrArg (fun x : CounterSemigroup => x.1.2) heq
    exact Bool.false_ne_true hb

/-- Rectangular-group multiplication on `Base`: `(a₁, g₁, b₁) * (a₂, g₂, b₂) = (a₁, g₁ + g₂, b₂)`.
-/
def baseMul (q₁ q₂ : Base) : Base :=
  (q₁.1, q₁.2.1 + q₂.2.1, q₂.2.2)

private lemma baseMul_assoc (q₁ q₂ q₃ : Base) :
    baseMul (baseMul q₁ q₂) q₃ = baseMul q₁ (baseMul q₂ q₃) := by
  simp [baseMul, add_assoc]

noncomputable instance instSemigroupCounterSemigroup : Semigroup CounterSemigroup where
  mul x y := emb (baseMul (proj x) (proj y))
  mul_assoc x y z := by
    change emb (baseMul (proj (emb (baseMul (proj x) (proj y)))) (proj z)) =
      emb (baseMul (proj x) (proj (emb (baseMul (proj y) (proj z)))))
    rw [proj_emb, proj_emb, baseMul_assoc]

/-- The minimal two-sided ideal `K = Set.range emb = {zStar}ᶜ` of `CounterSemigroup`. -/
def minIdeal : Set CounterSemigroup := Set.range emb

private lemma minIdeal_eq_compl_zStar : minIdeal = ({zStar} : Set CounterSemigroup)ᶜ := by
  ext x
  simp only [minIdeal, Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, rfl⟩; exact emb_ne_zStar q
  · intro hne
    refine ⟨proj x, Subtype.ext ?_⟩
    rcases x with ⟨⟨q, b⟩, hx⟩
    classical
    rcases hx with ⟨hnotC, hb⟩ | ⟨hC0, hb⟩
    · simp only [Set.mem_singleton_iff] at hb; subst hb
      change q ∉ approachSet at hnotC
      simp [emb, proj, hnotC]
    · simp only [Set.mem_singleton_iff] at hb; subst hb
      rcases hC0 with hC | h0
      · change q ∈ approachSet at hC
        simp [emb, proj, hC]
      · simp only [Set.mem_singleton_iff] at h0; subst h0
        exact absurd rfl hne

/-- `minIdeal` is the minimal nonempty two-sided ideal of `CounterSemigroup`. -/
theorem isMinimalIdeal_minIdeal : IsMinimalIdeal minIdeal := by
  refine ⟨⟨⟨emb basePt, basePt, rfl⟩, fun _ _ _ => ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩, ?_⟩
  rintro I ⟨⟨u, hu⟩, hI⟩ _ ⟨⟨a, g, b⟩, rfl⟩
  let vL : CounterSemigroup := emb (a, g - (proj u).2.1, (proj u).2.2)
  let vR : CounterSemigroup := emb ((proj u).1, 0, b)
  have h1 : vL * u ∈ I := (hI u hu vL).2
  have h2 : (vL * u) * vR ∈ I := (hI (vL * u) h1 vR).1
  have heq : (vL * u) * vR = emb (a, g, b) := by
    change emb (baseMul (proj (emb (baseMul (proj vL) (proj u)))) (proj vR)) = emb (a, g, b)
    simp [vL, vR, baseMul]
  rwa [heq] at h2

/-- `minIdeal` is not closed in `CounterSemigroup`. -/
theorem not_isClosed_minIdeal : ¬ IsClosed minIdeal := by
  rw [minIdeal_eq_compl_zStar, isClosed_compl_iff]
  intro hopen
  rw [isOpen_induced_iff] at hopen
  obtain ⟨U, hU, hUeq⟩ := hopen
  have hzU : (basePt, true) ∈ U := by
    have : zStar ∈ Subtype.val ⁻¹' U := by rw [hUeq]; rfl
    exact this
  have hV : IsOpen {q : Base | (q, true) ∈ U} :=
    hU.preimage (Continuous.prodMk_left true)
  obtain ⟨n, hn⟩ := exists_witnessBase_mem hV hzU
  have hmemC : witnessBase n ∈ approachSet :=
    Set.mem_iUnion.mpr ⟨n, witnessBase_mem_slice n⟩
  have hemb_val : (emb (witnessBase n)).1 = (witnessBase n, true) := by
    classical
    simp [emb, hmemC]
  have hemb_in : emb (witnessBase n) ∈ ({zStar} : Set CounterSemigroup) := by
    rw [← hUeq]
    change (emb (witnessBase n)).1 ∈ U
    rwa [hemb_val]
  exact emb_ne_zStar (witnessBase n) hemb_in

/-! ### Part 3: Proof that `CounterSemigroup` is polytopological -/

/-- Continuity criterion for maps `emb ∘ f : CounterSemigroup → CounterSemigroup`. -/
private lemma continuous_emb_comp {f : CounterSemigroup → Base} (hf : Continuous f)
    (hcl : IsClopen {x : CounterSemigroup | f x ∈ approachSet}) :
    Continuous (fun x => emb (f x)) := by
  classical
  have h2 : Continuous (fun x : CounterSemigroup =>
      if f x ∈ approachSet then true else false) := by
    refine continuous_discrete_rng.mpr fun b => ?_
    cases b
    · convert hcl.isClosed.isOpen_compl using 1
      ext x; simp
    · convert hcl.isOpen using 1
      ext x; simp
  have hval : Continuous (fun x : CounterSemigroup => (emb (f x)).1) := by
    have heq : (fun x : CounterSemigroup => (emb (f x)).1) =
        fun x => (f x, if f x ∈ approachSet then true else false) := by
      ext x : 1; dsimp only [emb]; split_ifs <;> rfl
    rw [heq]
    exact hf.prodMk h2
  exact hval.subtype_mk fun x => (emb (f x)).2

/-- Divisibility obstruction: for `d ≥ 2` and any `c : ProfGroup`, `d • g + c ∉ shell n` for all
sufficiently large `n`. -/
private lemma exists_bound_not_mem_shell {d : ℕ} (hd : 2 ≤ d) (c : ProfGroup) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ g : ProfGroup, d • g + c ∉ shell n := by
  by_cases hex : ∃ m₀ : ℕ, ∀ z : Factor m₀, d • z + c m₀ ≠ 0
  · rcases hex with ⟨m₀, hm₀⟩
    refine ⟨m₀ + 1, fun n hn g hg => ?_⟩
    exact hm₀ (g m₀) (hg.1 m₀ (by omega))
  · refine ⟨d, fun n hn g hg => ?_⟩
    obtain ⟨z₀, hz₀⟩ : ∃ z : Factor n, d • z + c n = 0 := by
      by_contra hno
      exact hex ⟨n, fun z hz => hno ⟨z, hz⟩⟩
    have hcn : c n = -(d • z₀) := eq_neg_of_add_eq_zero_right hz₀
    have h1 : d • (g n - z₀) = (1 : ZMod (modAt n)) := by
      rw [nsmul_eq_mul, mul_sub, ← nsmul_eq_mul, ← nsmul_eq_mul, sub_eq_add_neg, ← hcn]
      exact hg.2
    let w : ZMod (modAt n) := g n - z₀
    have hmul : ((d * w.val : ℕ) : ZMod (modAt n)) = 1 := by
      simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using h1
    have hval : (d * w.val) % modAt n = 1 := by
      have := congrArg ZMod.val hmul
      rwa [ZMod.val_natCast, ZMod.val_one] at this
    have hdvdM : d ∣ modAt n :=
      Nat.dvd_factorial (by omega) (by omega)
    have hdvd1 : d ∣ 1 := by
      have hdiv := (Nat.div_add_mod (d * w.val) (modAt n)).symm
      rw [hval] at hdiv
      have hsub : d ∣ d * w.val := Nat.dvd_mul_right d w.val
      have hq : d ∣ modAt n * (d * w.val / modAt n) := dvd_mul_of_dvd_left hdvdM _
      exact (Nat.dvd_add_right hq).mp (hdiv ▸ hsub)
    have : d ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd1
    omega

/-- Left `OnePoint ℕ` coordinate determined by `a₀ : Option CounterSemigroup`. -/
private def optLeft : Option CounterSemigroup → CounterSemigroup → OnePoint ℕ
  | none, x => (proj x).1
  | some u, _ => (proj u).1

/-- Right `OnePoint ℕ` coordinate determined by `a_last : Option CounterSemigroup`. -/
private def optRight : Option CounterSemigroup → CounterSemigroup → OnePoint ℕ
  | none, x => (proj x).2.2
  | some u, _ => (proj u).2.2

/-- `ProfGroup` contribution of an optional coefficient in `X¹`. -/
private def optGrp : Option CounterSemigroup → ProfGroup
  | none => 0
  | some u => (proj u).2.1

/-- Sum of `ProfGroup` contributions along a list of optional coefficients. -/
private def listGrp : List (Option CounterSemigroup) → ProfGroup
  | [] => 0
  | a :: as => optGrp a + listGrp as

/-- Last coefficient of `(a₁ :: as)`. -/
private def lastCoeff (a₁ : Option CounterSemigroup) :
    List (Option CounterSemigroup) → Option CounterSemigroup
  | [] => a₁
  | a :: as => lastCoeff a as

@[simp]
private lemma proj_mul (x y : CounterSemigroup) :
    proj (x * y) = baseMul (proj x) (proj y) :=
  proj_emb _

private lemma proj_step (a₀ a₁ : Option CounterSemigroup) (x : CounterSemigroup) :
    proj (mulOptRight (mulOptLeft a₀ x) a₁) =
      (optLeft a₀ x, (proj x).2.1 + (optGrp a₀ + optGrp a₁), optRight a₁ x) := by
  cases a₀ <;> cases a₁ <;>
    simp [mulOptLeft, mulOptRight, optLeft, optRight, optGrp, baseMul, add_comm, add_left_comm]

private lemma polyMap_nonempty_eq (as : List (Option CounterSemigroup)) :
    ∀ (a₀ a₁ a₂ : Option CounterSemigroup) (x : CounterSemigroup),
      polyMap a₀ a₁ (a₂ :: as) x =
        emb (optLeft a₀ x,
          (as.length + 2) • (proj x).2.1 + (optGrp a₀ + optGrp a₁ + optGrp a₂ + listGrp as),
          optRight (lastCoeff a₂ as) x) := by
  induction as with
  | nil =>
    intro a₀ a₁ a₂ x
    let u := mulOptRight (mulOptLeft a₀ x) a₁
    have hu : proj u = (optLeft a₀ x, (proj x).2.1 + (optGrp a₀ + optGrp a₁), optRight a₁ x) :=
      proj_step a₀ a₁ x
    change mulOptRight (u * x) a₂ = _
    have hux : u * x = emb (optLeft a₀ x,
        2 • (proj x).2.1 + (optGrp a₀ + optGrp a₁), (proj x).2.2) := by
      change emb (baseMul (proj u) (proj x)) = _
      rw [hu]
      simp only [baseMul, two_nsmul, add_comm, add_left_comm]
    cases a₂ with
    | none =>
      simpa [mulOptRight, optGrp, listGrp, lastCoeff, optRight] using hux
    | some w =>
      change emb (baseMul (proj (u * x)) (proj w)) = _
      rw [hux, proj_emb]
      simp [baseMul, optGrp, listGrp, lastCoeff, optRight, add_assoc]
  | cons a₃ rest ih =>
    intro a₀ a₁ a₂ x
    let u := mulOptRight (mulOptLeft a₀ x) a₁
    have hu : proj u = (optLeft a₀ x, (proj x).2.1 + (optGrp a₀ + optGrp a₁), optRight a₁ x) :=
      proj_step a₀ a₁ x
    change polyMap (some u) a₂ (a₃ :: rest) x = _
    rw [ih (some u) a₂ a₃ x]
    have hL : optLeft (some u) x = optLeft a₀ x := by simp [optLeft, hu]
    have hG : optGrp (some u) = (proj x).2.1 + (optGrp a₀ + optGrp a₁) := by simp [optGrp, hu]
    rw [hL, hG]
    congr 1
    ext1
    · rfl
    ext1
    · have hlen : rest.length + 1 + 2 = (rest.length + 2) + 1 := by omega
      rw [List.length_cons, listGrp, hlen, succ_nsmul _ (rest.length + 2)]
      simp only [add_assoc, add_comm, add_left_comm]
    · rfl

private lemma continuous_optLeft (a₀ : Option CounterSemigroup) : Continuous (optLeft a₀) := by
  cases a₀ with
  | none => exact continuous_fst.comp continuous_proj
  | some _ => exact continuous_const

private lemma continuous_optRight (a : Option CounterSemigroup) : Continuous (optRight a) := by
  cases a with
  | none => exact (continuous_snd.comp continuous_snd).comp continuous_proj
  | some _ => exact continuous_const

private lemma continuous_affine_grp (d : ℕ) (c : ProfGroup) :
    Continuous (fun x : CounterSemigroup => d • (proj x).2.1 + c) := by
  refine continuous_pi fun m => ?_
  have hproj_m : Continuous (fun x : CounterSemigroup => (proj x).2.1 m) :=
    (continuous_apply m).comp ((continuous_fst.comp continuous_snd).comp continuous_proj)
  have haff : Continuous (fun z : Factor m => d • z + c m) := continuous_of_discreteTopology
  exact haff.comp hproj_m

private lemma continuous_emb_poly (a₀ aR : Option CounterSemigroup) (d : ℕ) (c : ProfGroup)
    (hcase : a₀.isSome = true ∨ aR.isSome = true ∨ 2 ≤ d) :
    Continuous (fun x : CounterSemigroup =>
      emb (optLeft a₀ x, d • (proj x).2.1 + c, optRight aR x)) := by
  let f : CounterSemigroup → Base := fun x => (optLeft a₀ x, d • (proj x).2.1 + c, optRight aR x)
  have hf : Continuous f :=
    (continuous_optLeft a₀).prodMk ((continuous_affine_grp d c).prodMk (continuous_optRight aR))
  refine continuous_emb_comp hf ?_
  have hslice_cl : ∀ n : ℕ, IsClopen {x : CounterSemigroup | f x ∈ slice n} := fun n =>
    (isClopen_slice n).preimage hf
  rcases hcase with ha₀ | haR | hd
  · cases a₀ with
    | none => simp at ha₀
    | some u =>
      cases hu : (proj u).1 using OnePoint.rec with
      | infty =>
        have hempty : {x : CounterSemigroup | f x ∈ approachSet} = ∅ := by
          ext x
          simp [approachSet, slice, f, optLeft, hu]
        rw [hempty]; exact isClopen_empty
      | coe n₀ =>
        have hsingle : {x : CounterSemigroup | f x ∈ approachSet} =
            {x : CounterSemigroup | f x ∈ slice n₀} := by
          ext x
          change f x ∈ approachSet ↔ f x ∈ slice n₀
          simp only [approachSet, Set.mem_iUnion]
          refine ⟨?_, fun h => ⟨n₀, h⟩⟩
          rintro ⟨n, hn⟩
          have hnn : n = n₀ := by
            have : (n₀ : OnePoint ℕ) = (n : OnePoint ℕ) := hu ▸ hn.1
            exact OnePoint.coe_injective this.symm
          rwa [← hnn]
        rw [hsingle]; exact hslice_cl n₀
  · cases aR with
    | none => simp at haR
    | some u =>
      cases hu : (proj u).2.2 using OnePoint.rec with
      | infty =>
        have hempty : {x : CounterSemigroup | f x ∈ approachSet} = ∅ := by
          ext x
          simp [approachSet, slice, f, optRight, hu]
        rw [hempty]; exact isClopen_empty
      | coe n₀ =>
        have hsingle : {x : CounterSemigroup | f x ∈ approachSet} =
            {x : CounterSemigroup | f x ∈ slice n₀} := by
          ext x
          change f x ∈ approachSet ↔ f x ∈ slice n₀
          simp only [approachSet, Set.mem_iUnion]
          refine ⟨?_, fun h => ⟨n₀, h⟩⟩
          rintro ⟨n, hn⟩
          have hnn : n = n₀ := by
            have : (n₀ : OnePoint ℕ) = (n : OnePoint ℕ) := hu ▸ hn.2.2
            exact OnePoint.coe_injective this.symm
          rwa [← hnn]
        rw [hsingle]; exact hslice_cl n₀
  · obtain ⟨N, hN⟩ := exists_bound_not_mem_shell hd c
    have hfin : {x : CounterSemigroup | f x ∈ approachSet} =
        ⋃ n ∈ Finset.range N, {x : CounterSemigroup | f x ∈ slice n} := by
      ext x
      change f x ∈ approachSet ↔ x ∈ ⋃ n ∈ Finset.range N, {x | f x ∈ slice n}
      simp only [approachSet, Set.mem_iUnion, Finset.mem_range]
      refine ⟨?_, fun ⟨n, _, hn⟩ => ⟨n, hn⟩⟩
      rintro ⟨n, hn⟩
      refine ⟨n, ?_, hn⟩
      by_contra hge
      exact hN n (by omega) (proj x).2.1 hn.2.1
    rw [hfin]
    exact isClopen_biUnion_finset fun n _ => hslice_cl n

/-- `CounterSemigroup` is a polytopological semigroup: every polynomial map is continuous. -/
theorem isPolytopological_counterSemigroup : IsPolytopologicalSemigroup CounterSemigroup := by
  intro a₀ a₁ as
  cases as with
  | nil =>
    cases a₀ with
    | none =>
      cases a₁ with
      | none => exact continuous_id
      | some w =>
        have heq : polyMap none (some w) [] =
            fun x => emb (optLeft none x, 1 • (proj x).2.1 + (optGrp none + optGrp (some w)),
              optRight (some w) x) := by
          funext x
          change emb (baseMul (proj x) (proj w)) = _
          simp [optLeft, optRight, optGrp, baseMul]
        rw [heq]
        exact continuous_emb_poly none (some w) 1 _ (Or.inr (Or.inl rfl))
    | some u =>
      have heq : polyMap (some u) a₁ [] =
          fun x => emb (optLeft (some u) x, 1 • (proj x).2.1 + (optGrp (some u) + optGrp a₁),
            optRight a₁ x) := by
        funext x
        cases a₁ with
        | none =>
          change emb (baseMul (proj u) (proj x)) = _
          simp [optLeft, optRight, optGrp, baseMul, add_comm]
        | some w =>
          change emb (baseMul (proj (emb (baseMul (proj u) (proj x)))) (proj w)) = _
          simp [optLeft, optRight, optGrp, baseMul, add_comm, add_left_comm]
      rw [heq]
      exact continuous_emb_poly (some u) a₁ 1 _ (Or.inl rfl)
  | cons a₂ rest =>
    have heq : polyMap a₀ a₁ (a₂ :: rest) =
        fun x => emb (optLeft a₀ x,
          (rest.length + 2) • (proj x).2.1 + (optGrp a₀ + optGrp a₁ + optGrp a₂ + listGrp rest),
          optRight (lastCoeff a₂ rest) x) :=
      funext (polyMap_nonempty_eq rest a₀ a₁ a₂)
    rw [heq]
    exact continuous_emb_poly a₀ (lastCoeff a₂ rest) (rest.length + 2) _
      (Or.inr (Or.inr (by omega)))

/-! ### Part 4: Universe-polymorphic disproof and positive finite-subgroup dichotomy -/

/-- Lift of `CounterSemigroup` to an arbitrary universe `u`. -/
abbrev UCounterSemigroup : Type u := ULift.{u} CounterSemigroup

noncomputable instance instSemigroupUCounter : Semigroup UCounterSemigroup where
  mul x y := ULift.up (x.down * y.down)
  mul_assoc x y z := congr_arg ULift.up (mul_assoc x.down y.down z.down)

private lemma ulift_polyMap (as : List (Option UCounterSemigroup)) :
    ∀ (a₀ a₁ : Option UCounterSemigroup) (x : UCounterSemigroup),
      polyMap a₀ a₁ as x =
        ULift.up (polyMap (a₀.map ULift.down) (a₁.map ULift.down)
          (as.map (Option.map ULift.down)) x.down) := by
  induction as with
  | nil =>
    intro a₀ a₁ x
    cases a₀ <;> cases a₁ <;> rfl
  | cons a₂ rest ih =>
    intro a₀ a₁ x
    have hstep : Option.map ULift.down (some (mulOptRight (mulOptLeft a₀ x) a₁)) =
        some (mulOptRight (mulOptLeft (a₀.map ULift.down) x.down)
          (a₁.map ULift.down)) := by
      cases a₀ <;> cases a₁ <;> rfl
    change polyMap (some (mulOptRight (mulOptLeft a₀ x) a₁)) a₂ rest x = _
    rw [ih, hstep]
    rfl

/-- Universe-polymorphic disproof of MathOverflow 428694: in every universe `u`, there exists a
nonempty compact Hausdorff polytopological semigroup whose minimal two-sided ideal is not closed. -/
theorem mathoverflow_428694 :
    ¬ (∀ (X : Type u) [Semigroup X] [TopologicalSpace X] [CompactSpace X] [T2Space X]
        [Nonempty X],
        IsPolytopologicalSemigroup X →
        ∀ K : Set X, IsMinimalIdeal K → IsClosed K) := by
  intro h
  have hpoly : IsPolytopologicalSemigroup UCounterSemigroup := fun a₀ a₁ as => by
    have heq : polyMap a₀ a₁ as =
        fun x : UCounterSemigroup =>
          ULift.up (polyMap (a₀.map ULift.down) (a₁.map ULift.down)
            (as.map (Option.map ULift.down)) x.down) :=
      funext (ulift_polyMap as a₀ a₁)
    rw [heq]
    exact continuous_uliftUp.comp
      ((isPolytopological_counterSemigroup _ _ _).comp continuous_uliftDown)
  let Ku : Set UCounterSemigroup := ULift.down ⁻¹' minIdeal
  have hmin : IsMinimalIdeal Ku := by
    rcases isMinimalIdeal_minIdeal with ⟨⟨⟨x₀, hx₀⟩, hideal⟩, hleast⟩
    refine ⟨⟨⟨ULift.up x₀, hx₀⟩, fun x hx y =>
      ⟨(hideal x.down hx y.down).1, (hideal x.down hx y.down).2⟩⟩, ?_⟩
    intro I ⟨⟨u, hu⟩, hI⟩ x hx
    let Id : Set CounterSemigroup := ULift.up ⁻¹' I
    have hId : IsTwoSidedIdeal Id :=
      ⟨⟨u.down, hu⟩, fun a ha b => ⟨(hI _ ha (ULift.up b)).1, (hI _ ha (ULift.up b)).2⟩⟩
    exact hleast Id hId hx
  have : T2Space UCounterSemigroup :=
    ⟨fun x y hxy => by
      obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation (mt (congr_arg ULift.up) hxy)
      refine ⟨ULift.down ⁻¹' U, ULift.down ⁻¹' V, hU.preimage continuous_uliftDown,
        hV.preimage continuous_uliftDown, hxU, hyV, Set.disjoint_left.mpr fun z hzU hzV =>
          Set.disjoint_left.mp hdisj hzU hzV⟩⟩
  have hcl : IsClosed Ku := h UCounterSemigroup hpoly Ku hmin
  exact not_isClosed_minIdeal (hcl.preimage continuous_uliftUp)

/-! #### Companion positive theorem: finite corners force the minimal ideal to be closed -/

private def IsMinRightIdeal {X : Type u} [Semigroup X] (R : Set X) : Prop :=
  (R.Nonempty ∧ ∀ r ∈ R, ∀ x : X, r * x ∈ R) ∧
    ∀ R' : Set X, (R'.Nonempty ∧ ∀ r ∈ R', ∀ x : X, r * x ∈ R') → R' ⊆ R → R' = R

private lemma mem_minRightIdeal_of_mem_minimalIdeal {X : Type u} [Semigroup X]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    (hleft : ∀ a : X, Continuous (fun x : X => a * x))
    {K : Set X} (hK : IsMinimalIdeal K) {k : X} (hk : k ∈ K) :
    ∃ R : Set X, IsMinRightIdeal R ∧ k ∈ R := by
  let P : Set (Set X) := {R | IsClosed R ∧ R.Nonempty ∧ ∀ r ∈ R, ∀ x : X, r * x ∈ R}
  have hUnivP : Set.univ ∈ P :=
    ⟨isClosed_univ, Set.univ_nonempty, fun _ _ _ => Set.mem_univ _⟩
  have hex_min : ∃ R : Set X, Minimal (· ∈ P) R := by
    refine zorn_superset P fun c hcP hchain => ?_
    rcases c.eq_empty_or_nonempty with rfl | hcn
    · exact ⟨Set.univ, hUnivP, fun _ h => False.elim h⟩
    refine ⟨⋂ R ∈ c, R, ⟨isClosed_biInter fun R hR => (hcP hR).1, ?_, ?_⟩,
      fun R hR => Set.biInter_subset_of_mem hR⟩
    · have : Nonempty c := hcn.to_subtype
      have hdir : Directed (· ≥ ·) (fun R : c => (R : Set X)) := by
        rintro ⟨R₁, h₁⟩ ⟨R₂, h₂⟩
        rcases hchain.total h₁ h₂ with h12 | h21
        · exact ⟨⟨R₁, h₁⟩, subset_rfl, h12⟩
        · exact ⟨⟨R₂, h₂⟩, h21, subset_rfl⟩
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (t := fun R : c => (R : Set X)) hdir
        (fun R => (hcP R.2).2.1) (fun R => (hcP R.2).1.isCompact) (fun R => (hcP R.2).1)
      exact ⟨x, Set.mem_iInter₂.mpr fun R hR => Set.mem_iInter.mp hx ⟨R, hR⟩⟩
    · intro r hr x
      exact Set.mem_iInter₂.mpr fun R hR => (hcP hR).2.2 r (Set.mem_iInter₂.mp hr R hR) x
  obtain ⟨R₀, hR₀P, hR₀min⟩ := hex_min
  have hR₀ : IsMinRightIdeal R₀ := by
    refine ⟨⟨hR₀P.2.1, hR₀P.2.2⟩, fun R' ⟨⟨r, hr⟩, hR'⟩ hsub => le_antisymm hsub ?_⟩
    let rX : Set X := Set.range (fun x : X => r * x)
    have hrXP : rX ∈ P :=
      ⟨(isCompact_range (hleft r)).isClosed, ⟨r * r, r, rfl⟩,
        by rintro _ ⟨y, rfl⟩ x; exact ⟨y * x, (mul_assoc r y x).symm⟩⟩
    have hrX_sub : rX ⊆ R' := by rintro _ ⟨x, rfl⟩; exact hR' r hr x
    exact (hR₀min hrXP (hrX_sub.trans hsub)).trans hrX_sub
  let U : Set X := {x | ∃ R : Set X, IsMinRightIdeal R ∧ x ∈ R}
  have hU : IsTwoSidedIdeal U := by
    rcases hR₀.1.1 with ⟨r₀, hr₀⟩
    refine ⟨⟨r₀, R₀, hR₀, hr₀⟩, fun x ⟨R, hR, hxR⟩ y => ⟨⟨R, hR, hR.1.2 x hxR y⟩, ?_⟩⟩
    let yR : Set X := (fun z => y * z) '' R
    refine ⟨yR, ⟨⟨⟨y * x, x, hxR, rfl⟩, ?_⟩, ?_⟩, x, hxR, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ w
      exact ⟨z * w, hR.1.2 z hz w, (mul_assoc y z w).symm⟩
    · intro R' hR' hsub
      rcases hR'.1 with ⟨w, hw⟩
      rcases hsub hw with ⟨z₀, hz₀, hzw⟩
      change y * z₀ = w at hzw
      let T : Set X := {z ∈ R | y * z ∈ R'}
      have hT : T = R := hR.2 T
        ⟨⟨z₀, hz₀, hzw.symm ▸ hw⟩, fun z ⟨hz, hyz⟩ v =>
          ⟨hR.1.2 z hz v, by rw [← mul_assoc]; exact hR'.2 (y * z) hyz v⟩⟩
        fun _ hz => hz.1
      refine le_antisymm hsub ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [← hT] at hz
      exact hz.2
  exact hK.2 U hU hk

/-- Sharp positive dichotomy: if `X` is a nonempty compact Hausdorff polytopological semigroup
whose minimal two-sided ideal `K` contains an idempotent `e` with finite corner
`{e * x * e | x ∈ X}`, then `K` is closed in `X`. -/
theorem isClosed_minimalIdeal_of_finite_corner (X : Type u) [Semigroup X] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] (hpoly : IsPolytopologicalSemigroup X)
    (K : Set X) (hK : IsMinimalIdeal K) {e : X} (heK : e ∈ K) (he : e * e = e)
    (hfin : (Set.range fun x : X => e * x * e).Finite) :
    IsClosed K := by
  let S : Set X := Set.range fun x : X => e * x * e
  have hS_sub : S ⊆ K := by
    rintro _ ⟨x, rfl⟩
    exact (hK.1.2 (e * x) (hK.1.2 e heK x).1 e).1
  have hS_unit : ∀ g ∈ S, e * g = g ∧ g * e = g := by
    rintro _ ⟨x, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← mul_assoc, ← mul_assoc, he]
    · rw [mul_assoc, he]
  have hS_mul : ∀ g₁ ∈ S, ∀ g₂ ∈ S, g₁ * g₂ ∈ S := by
    intro g₁ h₁ g₂ h₂
    refine ⟨g₁ * g₂, ?_⟩
    change e * (g₁ * g₂) * e = g₁ * g₂
    rw [← mul_assoc, (hS_unit g₁ h₁).1, mul_assoc, (hS_unit g₂ h₂).2]
  have hS_factor : ∀ g ∈ S, ∃ u ∈ S, ∃ v ∈ S, u * g * v = e := by
    intro g hg
    let Ig : Set X := {w | ∃ a b : X, a * g * b = w}
    have hIg : IsTwoSidedIdeal Ig :=
      ⟨⟨e * g * e, e, e, rfl⟩, by
        rintro _ ⟨a, b, rfl⟩ y
        exact ⟨⟨a, b * y, by simp [mul_assoc]⟩, ⟨y * a, b, by simp [mul_assoc]⟩⟩⟩
    obtain ⟨a, b, hab⟩ := hK.2 Ig hIg heK
    refine ⟨e * a * e, ⟨a, rfl⟩, e * b * e, ⟨b, rfl⟩, ?_⟩
    calc (e * a * e) * g * (e * b * e)
        = e * a * (e * g) * (e * b) * e := by simp only [mul_assoc]
      _ = e * a * (g * e) * b * e := by rw [(hS_unit g hg).1]; simp only [mul_assoc]
      _ = e * (a * g * b) * e := by rw [(hS_unit g hg).2]; simp only [mul_assoc]
      _ = e := by rw [hab, he, he]
  have hS_idem : ∀ f ∈ S, f * f = f → f = e := by
    intro f hf hff
    obtain ⟨u, hu, v, hv, huv⟩ := hS_factor f hf
    let fv : S := ⟨f * v, hS_mul f hf v hv⟩
    let rMap : S → S := fun s => ⟨s.1 * fv.1, hS_mul s.1 s.2 fv.1 fv.2⟩
    have hsurj : Function.Surjective rMap := fun s => by
      let uf : S := ⟨u * f, hS_mul u hu f hf⟩
      refine ⟨⟨s.1 * uf.1, hS_mul s.1 s.2 uf.1 uf.2⟩, Subtype.ext ?_⟩
      change (s.1 * (u * f)) * (f * v) = s.1
      have hmid : (u * f) * (f * v) = e := by
        calc (u * f) * (f * v) = u * (f * f) * v := by simp only [mul_assoc]
          _ = u * f * v := by rw [hff]
          _ = e := huv
      rw [mul_assoc, hmid, (hS_unit s.1 s.2).2]
    have : Finite S := hfin.to_subtype
    have hinj : Function.Injective rMap := (Finite.surjective_iff_bijective.mp hsurj).injective
    have heS : e ∈ S := ⟨e, by change e * e * e = e; rw [he, he]⟩
    have hfe : rMap ⟨f, hf⟩ = rMap ⟨e, heS⟩ := Subtype.ext (by
      change f * (f * v) = e * (f * v)
      rw [← mul_assoc, hff, (hS_unit (f * v) fv.2).1])
    exact congrArg Subtype.val (hinj hfe)
  have hS_inv : ∀ g ∈ S, ∃ h ∈ S, g * h = e := by
    intro g hg
    let gp : ℕ → X := fun n => Nat.rec g (fun _ acc => acc * g) n
    have hpow : ∀ a b : ℕ, gp (a + b + 1) = gp a * gp b := fun a b => by
      induction b with
      | zero => rfl
      | succ b ih =>
        change gp (a + b + 1) * g = gp a * (gp b * g)
        rw [ih, mul_assoc]
    have hgp_mem : ∀ n, gp n ∈ S := fun n => by
      induction n with
      | zero => exact hg
      | succ n ih => exact hS_mul (gp n) ih g hg
    have : Finite S := hfin.to_subtype
    obtain ⟨i, j, hij, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨gp n, hgp_mem n⟩ : S))
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
    have hgp_eq : gp i = gp j := congrArg Subtype.val heq
    let d : ℕ := j - i
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
    have hstep : ∀ m : ℕ, m ≥ i → gp (m + d) = gp m := fun m hm => by
      rcases Nat.eq_or_lt_of_le hm with rfl | hgt
      · have : i + d = j := by omega
        rw [this, hgp_eq]
      · have h1 : m + d = i + d + (m - i - 1) + 1 := by omega
        have h2 : m = i + (m - i - 1) + 1 := by omega
        have hid : i + d = j := by omega
        rw [h1, hpow, hid, ← hgp_eq, ← hpow, ← h2]
    have hperiod : ∀ q m : ℕ, m ≥ i → gp (m + (q + 1) * d) = gp m := fun q => by
      induction q with
      | zero => intro m hm; simpa using hstep m hm
      | succ q ih =>
        intro m hm
        have : m + (q + 1 + 1) * d = (m + (q + 1) * d) + d := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        rw [this, hstep _ (by omega), ih m hm]
    let p : ℕ := (i + 1) * d - 1
    have hp_idem : gp p * gp p = gp p := by
      rw [← hpow]
      have harg : p + p + 1 = p + (i + 1) * d := by
        have : 1 ≤ (i + 1) * d := Nat.mul_pos (Nat.succ_pos i) hd_pos
        omega
      rw [harg]
      refine hperiod i p ?_
      have : i + 1 ≤ (i + 1) * d := Nat.le_mul_of_pos_right (i + 1) hd_pos
      omega
    have hpe : gp p = e := hS_idem (gp p) (hgp_mem p) hp_idem
    rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
    · have hge : g = e := by simpa [gp, hp0] using hpe
      exact ⟨e, ⟨e, by change e * e * e = e; rw [he, he]⟩, by rw [hge, he]⟩
    · refine ⟨gp (p - 1), hgp_mem (p - 1), ?_⟩
      have hcomm : ∀ q : ℕ, g * gp q = gp (q + 1) := fun q => by
        induction q with
        | zero => rfl
        | succ q ih =>
          change g * (gp q * g) = gp (q + 1) * g
          rw [← mul_assoc, ih]
      have harg : p - 1 + 1 = p := by omega
      rw [hcomm (p - 1), harg, hpe]
  have hfix : ∀ k ∈ K, ∀ h ∈ S, (e * k * e) * h = e → k * h * k = k := by
    intro k hk h hh hkh
    obtain ⟨R, hR, hkR⟩ := mem_minRightIdeal_of_mem_minimalIdeal
      (fun a => hpoly (some a) none []) hK hk
    let f : X := k * h
    have hff : f * f = f := by
      calc (k * h) * (k * h)
          = (k * (h * e)) * (k * (e * h)) := by
              rw [(hS_unit h hh).2, (hS_unit h hh).1]
        _ = k * h * ((e * k * e) * h) := by simp only [mul_assoc]
        _ = k * (h * e) := by rw [hkh, mul_assoc]
        _ = k * h := by rw [(hS_unit h hh).2]
    have hfR : f ∈ R := hR.1.2 k hkR h
    let fX : Set X := Set.range fun x : X => f * x
    have hfX_eq : fX = R := hR.2 fX
      ⟨⟨f * f, f, rfl⟩, by rintro _ ⟨y, rfl⟩ x; exact ⟨y * x, (mul_assoc f y x).symm⟩⟩
      (by rintro _ ⟨x, rfl⟩; exact hR.1.2 f hfR x)
    obtain ⟨w, hw⟩ : k ∈ fX := hfX_eq.symm ▸ hkR
    change f * w = k at hw
    calc k * h * k = f * k := rfl
      _ = f * (f * w) := by rw [← hw]
      _ = (f * f) * w := (mul_assoc f f w).symm
      _ = k := by rw [hff, hw]
  refine isClosed_of_closure_subset fun z hz => ?_
  let g₀ : X := e * z * e
  obtain ⟨h₀, hh₀, hgh₀⟩ := hS_inv g₀ ⟨z, rfl⟩
  let φ : X → X := polyMap (some e) (some e) []
  have hφ : Continuous φ := hpoly (some e) (some e) []
  let V : Set X := φ ⁻¹' (S \ {g₀})ᶜ
  have hV_open : IsOpen V := (hfin.sdiff.isClosed.isOpen_compl).preimage hφ
  have hzV : z ∈ V := fun h => h.2 rfl
  let P : X → X := polyMap none (some h₀) [none]
  have hP : Continuous P := hpoly none (some h₀) [none]
  have hP_eq : P z = z := by
    by_contra hne
    have hopen : IsOpen (V ∩ {x : X | P x = x}ᶜ) :=
      hV_open.inter (isClosed_eq hP continuous_id).isOpen_compl
    obtain ⟨k, ⟨hkV, hkP⟩, hkK⟩ := mem_closure_iff.mp hz _ hopen ⟨hzV, hne⟩
    have hkg : e * k * e = g₀ := by
      by_contra hkne
      exact hkV ⟨⟨k, rfl⟩, hkne⟩
    have : P k = k := hfix k hkK h₀ hh₀ (hkg ▸ hgh₀)
    exact hkP this
  have hzhK : z * h₀ ∈ K := (hK.1.2 h₀ (hS_sub hh₀) z).2
  have hP_mem : P z ∈ K := (hK.1.2 (z * h₀) hzhK z).1
  rwa [hP_eq] at hP_mem

/-- Corollary (explaining why Berglund–Junghenn–Milnes Example 5.5 cannot be polytopological): if
every element of the minimal ideal `K` of a nonempty compact Hausdorff polytopological semigroup
`X` is idempotent, then `K` is closed in `X`. -/
theorem isClosed_minimalIdeal_of_idempotent (X : Type u) [Semigroup X] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] (hpoly : IsPolytopologicalSemigroup X)
    (K : Set X) (hK : IsMinimalIdeal K) (hidem : ∀ k ∈ K, k * k = k) :
    IsClosed K := by
  rcases hK.1.1 with ⟨e, heK⟩
  have he : e * e = e := hidem e heK
  refine isClosed_minimalIdeal_of_finite_corner X hpoly K hK heK he ?_
  refine (Set.finite_singleton e).subset ?_
  rintro _ ⟨x, rfl⟩
  let g : X := e * x * e
  have hgK : g ∈ K := (hK.1.2 (e * x) (hK.1.2 e heK x).1 e).1
  let Ig : Set X := {w | ∃ a b : X, a * g * b = w}
  have hIg : IsTwoSidedIdeal Ig :=
    ⟨⟨g * g * g, g, g, rfl⟩, by
      rintro _ ⟨a, b, rfl⟩ y
      exact ⟨⟨a, b * y, by simp [mul_assoc]⟩, ⟨y * a, b, by simp [mul_assoc]⟩⟩⟩
  obtain ⟨a, b, hab⟩ := hK.2 Ig hIg heK
  let u : X := e * a * e
  let v : X := e * b * e
  have hge : g * e = g := by dsimp only [g]; rw [mul_assoc, he]
  have heg : e * g = g := by dsimp only [g]; rw [← mul_assoc, ← mul_assoc, he]
  have huv : u * g * v = e := by
    calc (e * a * e) * g * (e * b * e)
        = e * a * (e * g) * (e * b) * e := by simp only [mul_assoc]
      _ = e * a * (g * e) * b * e := by rw [heg]; simp only [mul_assoc]
      _ = e * (a * g * b) * e := by rw [hge]; simp only [mul_assoc]
      _ = e := by rw [hab, he, he]
  have hg_idem : g * g = g := hidem g hgK
  have hgvK : g * v ∈ K := (hK.1.2 g hgK v).1
  have hgv_idem : (g * v) * (g * v) = g * v := hidem (g * v) hgvK
  have hgv_e : g * v = e := by
    calc g * v = (e * g) * v := by rw [heg]
      _ = e * (g * v) := mul_assoc e g v
      _ = (u * g * v) * (g * v) := by rw [← huv]
      _ = u * ((g * v) * (g * v)) := by simp only [mul_assoc]
      _ = u * g * v := by rw [hgv_idem, ← mul_assoc]
      _ = e := huv
  calc g = g * e := hge.symm
    _ = g * (g * v) := by rw [hgv_e]
    _ = (g * g) * v := (mul_assoc g g v).symm
    _ = g * v := by rw [hg_idem]
    _ = e := hgv_e

end Mathoverflow428694

set_option linter.hashCommand false in
/--
info: 'Mathoverflow428694.mathoverflow_428694' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow428694.mathoverflow_428694

set_option linter.hashCommand false in
/--
info: 'Mathoverflow428694.isClosed_minimalIdeal_of_finite_corner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow428694.isClosed_minimalIdeal_of_finite_corner

set_option linter.hashCommand false in
/--
info: 'Mathoverflow428694.isClosed_minimalIdeal_of_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow428694.isClosed_minimalIdeal_of_idempotent
