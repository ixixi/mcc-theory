module

public import MCCTheory.Circuit.Machine
public import MCCTheory.Circuit.Support
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Support and rank bounds for realisations by two-stage circuits. -/

@[expose] public section
namespace MCCTheory.Circuit

variable {E I K : Type*} [Field K]

/-- Keep the common coefficient of the output in the residual even when we
subtract the contribution of the exports on all edge coordinates. -/
private def pad (q : E → K) : Option E → K
  | none => 0
  | some e => q e

private theorem pad_linear (a b : K) (u v : E → K) :
    pad (a • u + b • v) = a • pad u + b • pad v := by
  funext i
  cases i <;> simp [pad]

private theorem pad_smul (a : K) (u : E → K) :
    pad (a • u) = a • pad u := by
  funext i
  cases i <;> simp [pad]

private theorem pad_zero : pad (0 : E → K) = 0 := by
  funext i
  cases i <;> rfl

variable [Fintype E] [DecidableEq K]

private theorem supp_smul_eq {a : K} (ha : a ≠ 0) (x : Option E → K) :
    supp (a • x) = supp x := by
  ext i
  simp [supp, ha]

variable [DecidableEq E]

/-- Simulate a circuit modulo a subspace of edge vectors. The supports of
residuals evolve through the relaxed binary support model. -/
private theorem Run.residuals {A B : Set (Option E → K)} {n : ℕ}
    (hr : Run A n B) (V : Submodule K (E → K))
    (hA : ∀ x ∈ A, ∃ q ∈ V, (supp (x - pad q)).card ≤ 1) :
    ∃ m ≤ n, ∃ U, Available m U ∧ (∅ : Finset (Option E)) ∈ U ∧
      ∀ x ∈ B, ∃ q ∈ V, supp (x - pad q) ∈ U := by
  induction hr with
  | start => exact ⟨0, le_rfl, _, .inputs, by simp, hA⟩
  | gate _ hx hy a b ih =>
    obtain ⟨m, hm, U, hu, he, hs⟩ := ih
    obtain ⟨q, hq, hq'⟩ := hs _ hx
    obtain ⟨r, hr, hr'⟩ := hs _ hy
    have h := hu.gate hq' hr' (supp_linear a b _ _)
    refine ⟨m+1, Nat.succ_le_succ hm, _, h, Set.mem_insert_of_mem _ he, ?_⟩
    intro x hmem
    rcases Set.mem_insert_iff.mp hmem with rfl | hmem
    · refine ⟨a • q + b • r, V.add_mem (V.smul_mem _ hq) (V.smul_mem _ hr), ?_⟩
      rw [pad_linear, add_sub_add_comm, ← smul_sub, ← smul_sub]
      exact Set.mem_insert _ _
    · obtain ⟨v, hv, hv'⟩ := hs _ hmem
      exact ⟨v, hv, Set.mem_insert_of_mem _ hv'⟩
  | scale _ hx a ih =>
    obtain ⟨m, hm, U, hu, he, hs⟩ := ih
    refine ⟨m, hm, U, hu, he, ?_⟩
    intro x hmem
    rcases Set.mem_insert_iff.mp hmem with rfl | hmem
    · obtain ⟨v, hv, hv'⟩ := hs _ hx
      refine ⟨a • v, V.smul_mem _ hv, ?_⟩
      rw [pad_smul, ← smul_sub]
      by_cases ha : a = 0
      · simpa [ha, supp] using he
      · rwa [supp_smul_eq ha]
    · exact hs x hmem
  | weaken _ hle ih =>
    obtain ⟨m, hm, h⟩ := ih
    exact ⟨m, hm.trans hle, h⟩

private theorem raw_small {x : Option E → K} (hx : x ∈ raw K (Option E)) :
    (supp x).card ≤ 1 := by
  rcases Set.mem_insert_iff.mp hx with rfl | ⟨j, rfl⟩
  · simp [supp]
  have h : supp (wire K j) ⊆ {j} := by
    intro i hi
    by_contra hn
    have hij : i ≠ j := by simpa using hn
    simp [supp, wire, hij] at hi
  exact (Finset.card_le_card h).trans (by simp)

private theorem Run.supports {B : Set (Option E → K)} {n : ℕ}
    (hr : Run (raw K (Option E)) n B) :
    ∃ m ≤ n, ∃ U, Available m U ∧ ∀ x ∈ B, supp x ∈ U := by
  obtain ⟨m, hm, U, hu, _, hs⟩ := hr.residuals ⊥
    (fun x hx => ⟨0, Submodule.zero_mem _, by simpa [pad_zero] using raw_small hx⟩)
  refine ⟨m, hm, U, hu, ?_⟩
  intro x hx
  obtain ⟨q, hq, hq'⟩ := hs x hx
  have heq : q = 0 := by simpa using hq
  simpa [heq, pad_zero] using hq'

private def edgePart (x : Option E → K) (e : E) : K := x (some e)

/-- Moving all edge coefficients of an export into the approximating subspace
leaves just its common coordinate. Thus each private input costs at most one
support position in the residual simulation. -/
private theorem private_input {X : Finset (Option E → K)} {x : Option E → K}
    (hx : x ∈ raw K (Option E) ∪ (↑X : Set _)) :
    ∃ q ∈ Submodule.span K (↑(X.image edgePart) : Set (E → K)),
      (supp (x - pad q)).card ≤ 1 := by
  rcases hx with hx | hx
  · exact ⟨0, Submodule.zero_mem _, by simpa [pad_zero] using raw_small hx⟩
  refine ⟨edgePart x, Submodule.subset_span (Finset.mem_image_of_mem _ hx), ?_⟩
  have h : supp (x - pad (edgePart x)) ⊆ {none} := by
    intro i hi
    cases i with
    | none => simp
    | some e => exact ((Finset.mem_filter.mp hi).2 (by simp [pad, edgePart])).elim
  exact (Finset.card_le_card h).trans (by simp)

omit [Fintype E] in
/-- Count positions in `S` by paying separately for a set of errors and
a set of available input coordinates. -/
private theorem card_with_errors (S bad : Finset E) (T : Finset (Option E))
    (h : ∀ e ∈ S, e ∉ bad → some e ∈ T) :
    S.card ≤ (T.erase none).card + bad.card := by
  have hsub : (S \ bad).card ≤ (T.erase none).card := by
    apply Finset.card_le_card_of_injOn some
    · intro e he
      obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp he
      exact Finset.mem_erase.mpr ⟨by simp, h _ h₁ h₂⟩
    · intro x _ y _ hxy
      exact Option.some.inj hxy
  exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hsub _)

private theorem row_error {p : Finset E} {y : Option E → K} {q : E → K} {g ε : ℕ}
    (hs : (supp (y - pad q)).card ≤ g + 1)
    (he : errors p (edgePart y) + (if y none = 1 then 0 else 1) ≤ ε) :
    errors p q ≤ g + ε := by
  let T := supp (y - pad q)
  have h : errors p q ≤ (T.erase none).card + errors p (edgePart y) := by
    apply card_with_errors
    intro e he hbad
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at he hbad
    change y (some e) = _ at hbad
    simp [T, supp, pad, sub_ne_zero, hbad, Ne.symm he]
  change T.card ≤ g + 1 at hs
  by_cases hr : y none = 1
  · have hmem : none ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pad, hr]⟩
    have := Finset.card_erase_add_one hmem
    rw [ite_eq_left hr] at he
    omega
  · have := Finset.card_le_card (Finset.erase_subset none T)
    rw [ite_eq_right hr] at he
    omega

variable {p : I → Finset E} {s h : ℕ} {g ε : I → ℕ}

/-- The edge contributions of the exports give a common space of dimension
at most `s`, with one approximation at radius `g i + ε i` for each row. -/
theorem TwoStage.approximation (hc : TwoStage K p s h g ε) :
    ∃ q : I → E → K, (∀ R : Finset I, LinearIndependent K (fun i : R => q i.val) →
      R.card ≤ s) ∧ ∀ i, errors (p i) (q i) ≤ g i + ε i := by
  obtain ⟨_, _, X, hX, _, hrow⟩ := hc
  let V := Submodule.span K (↑(X.image edgePart) : Set (E → K))
  have hq : ∀ i, ∃ q ∈ V, errors (p i) q ≤ g i + ε i := by
    intro i
    obtain ⟨_, hr, y, hy, he⟩ := hrow i
    obtain ⟨m, hm, U, hu, _, hs⟩ := hr.residuals V (fun _ hx => private_input hx)
    obtain ⟨q, hv, hq⟩ := hs y hy
    exact ⟨q, hv, row_error ((hu.single_bound hq).trans (Nat.succ_le_succ hm)) he⟩
  choose q hv he using hq
  refine ⟨q, ?_, he⟩
  intro R hlin
  let v : R → V := fun i => ⟨q i.val, hv i.val⟩
  have hvlin : LinearIndependent K v := LinearIndependent.of_comp V.subtype hlin
  have hrank : Module.finrank K V ≤ (X.image edgePart).card :=
    finrank_span_finset_le_card _
  rw [← Fintype.card_coe]
  exact hvlin.fintype_card_le_finrank.trans
    (hrank.trans (Finset.card_image_le.trans hX))

omit [Fintype E] [DecidableEq K] [DecidableEq E] in
/-- Append just the private runs of a chosen set of representatives to one
copy of the prelude. The additional forms are retained but never required by
the succeeding private runs. -/
private theorem Run.collect {A P D : Set (Option E → K)}
    {B : I → Set (Option E → K)}
    (hp : Run A h P) (hd : D ⊆ P) (hb : ∀ i, Run D (g i) (B i)) (R : Finset I) :
    ∃ U, Run A (h + ∑ i ∈ R, g i) U ∧ P ⊆ U ∧ ∀ i ∈ R, B i ⊆ U := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨P, by simpa using hp, Set.Subset.rfl, by simp⟩
  | @insert i R hi ih =>
    obtain ⟨U, hu, hpu, hbu⟩ := ih
    obtain ⟨V, hv, huv, hbv⟩ := hu.append (hb i) (hd.trans hpu)
    refine ⟨V, ?_, hpu.trans huv, ?_⟩
    · rw [Finset.sum_insert hi, add_comm (g i), ← add_assoc]
      exact hv
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hbv
      · exact (hbu _ hj).trans huv

/-- For the outputs of a single run, count each represented input coordinate
once, charging an extra slot only for rows with a zero common coefficient. -/
private theorem Run.row_support {A : Set (Option E → K)}
    {n : ℕ} (ha : Run (raw K (Option E)) n A) (R : Finset I)
    (y : I → Option E → K) (hy : ∀ i ∈ R, y i ∈ A) :
    (((R.image fun i => supp (y i)).biUnion id).erase none).card ≤
      n + ∑ i ∈ R, (if y i none = 1 then 0 else 1) := by
  obtain ⟨m, hm, U, hu, hs⟩ := ha.supports
  let f := fun i => supp (y i)
  have hcover := hu.union_bound none (R.image f) (by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    exact hs _ (hy _ hi))
  refine hcover.trans (Nat.add_le_add hm ?_)
  have hsub : ((R.image f).filter fun t => none ∉ t) ⊆
      (R.filter fun i => y i none ≠ 1).image f := by
    intro t ht
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩, rfl⟩
    intro hroot
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hroot]⟩)
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : y i none = 1 <;> simp [h]

/-- Gate lower bound for any selection of rows. Each target edge is either
in a selected output's support or in a row's mismatch set. No assumptions on
the geometry of the target supports or distinctness of the rows are needed. -/
theorem TwoStage.shared_bound (hc : TwoStage K p s h g ε) (R : Finset I) :
    (R.biUnion p).card ≤ h + ∑ i ∈ R, (g i + ε i) := by
  obtain ⟨P, hp, X, _, hx, hrow⟩ := hc
  choose B hb ho using hrow
  choose y hy he using ho
  obtain ⟨U, hu, _, hbu⟩ := hp.collect (Set.union_subset hp.subset hx) hb R
  have hcount := hu.row_support R y (fun i hi => hbu i hi (hy i))
  let bad (i : I) := Finset.univ.filter fun e => y i (some e) ≠ incidence K (p i) e
  let T := (R.image fun i => supp (y i)).biUnion id
  have hcard : (R.biUnion p).card ≤ (T.erase none).card + (R.biUnion bad).card := by
    apply card_with_errors
    intro e he hgood
    obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
    have hne : y i (some e) ≠ 0 := by
      intro hz
      exact hgood (Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hz, incidence, he]⟩⟩)
    exact Finset.mem_biUnion.mpr ⟨supp (y i), Finset.mem_image_of_mem _ hi,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  refine hcard.trans ((Nat.add_le_add hcount Finset.card_biUnion_le).trans ?_)
  rw [add_assoc, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  have hi : (bad i).card + (if y i none = 1 then 0 else 1) ≤ ε i := he i
  omega

end MCCTheory.Circuit
