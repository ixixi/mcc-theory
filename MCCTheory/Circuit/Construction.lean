module

public import MCCTheory.Circuit.Machine
public import MCCTheory.Tree.Centers
public import Mathlib.Data.Finset.Max

/-!
Construct a two-stage circuit from selected vertices. Compute each active
edge of the prelude once, then walk up or down the tree in the private runs.
All gates in this construction are additions or subtractions.
-/

@[expose] public section
namespace MCCTheory.Circuit
open Tree
variable {E I K : Type*} [DecidableEq E] [Field K]

/-- The path sum includes the common coordinate. -/
def pathForm (K : Type*) [Field K] (p : Finset E) : Option E → K
  | none => 1
  | some e => incidence K p e

/-- The fragment of the machine using only additions and subtractions. -/
inductive SignedRun (A : Set (Option E → K)) : ℕ → Set (Option E → K) → Prop
  | start : SignedRun A 0 A
  | add {n : ℕ} {B : Set (Option E → K)} {x y : Option E → K}
      (prev : SignedRun A n B) (hx : x ∈ B) (hy : y ∈ B) :
      SignedRun A (n + 1) (insert (x + y) B)
  | sub {n : ℕ} {B : Set (Option E → K)} {x y : Option E → K}
      (prev : SignedRun A n B) (hx : x ∈ B) (hy : y ∈ B) :
      SignedRun A (n + 1) (insert (x - y) B)
  | weaken {n m : ℕ} {B : Set (Option E → K)}
      (prev : SignedRun A n B) (le : n ≤ m) : SignedRun A m B

variable {A B : Set (Option E → K)} {n : ℕ} {T : Rooted E}

omit [DecidableEq E] in
theorem SignedRun.toRun (hr : SignedRun A n B) : Run A n B := by
  induction hr with
  | start => exact .start
  | add _ hx hy ih => simpa using ih.gate hx hy 1 1
  | sub _ hx hy ih => simpa [sub_eq_add_neg] using ih.gate hx hy 1 (-1)
  | weaken _ h ih => exact ih.weaken h

private theorem root_mem : pathForm K ∅ ∈ raw K (Option E) := by
  have h : pathForm K (∅ : Finset E) = wire K none := by
    funext e
    cases e <;> simp [pathForm, incidence, wire]
  rw [h]
  exact wire_mem_raw none

private theorem pathForm_tip (K : Type*) [Field K] (T : Rooted E) (e : E) :
    pathForm K (T.tip e) = pathForm K (T.before e) + wire K (some e) := by
  funext i
  cases i with
  | none => simp [pathForm, wire]
  | some d =>
    by_cases h : d = e
    · subst d
      simp [pathForm, incidence, wire, Rooted.tip, T.fresh e]
    · simp [pathForm, incidence, wire, Rooted.tip, h]

private theorem build_prelude (K : Type*) [Field K] (T : Rooted E)
    (U : Finset E) (hu : ∀ e ∈ U, T.before e ⊆ U) :
    ∃ B, SignedRun (raw K (Option E)) U.card B ∧
      ∀ e ∈ U, pathForm K (T.tip e) ∈ B := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · exact ⟨_, .start, by simp⟩
    obtain ⟨e, he, hm⟩ := U.exists_max_image (fun e => (T.before e).card) hne
    have hclosed : ∀ d ∈ U.erase e, T.before d ⊆ U.erase e := by
      intro d hd a ha
      have hdu := (Finset.mem_erase.mp hd).2
      refine Finset.mem_erase.mpr ⟨?_, hu d hdu ha⟩
      rintro rfl
      have hl := Finset.card_le_card (Rooted.tip_subset (T.parent d) ha)
      rw [Rooted.tip, Finset.card_insert_of_notMem (T.fresh _)] at hl
      exact Nat.not_succ_le_self _ (hl.trans (hm d hdu))
    obtain ⟨B, hb, hsum⟩ := ih _ (Finset.erase_ssubset he) hclosed
    have hprev : pathForm K (T.before e) ∈ B := by
      rcases T.parent e with h | ⟨d, hd⟩
      · rw [h]
        exact hb.toRun.subset root_mem
      · have hmem : d ∈ T.before e := hd.symm ▸ Finset.mem_insert_self ..
        rw [hd]
        apply hsum d
        exact Finset.mem_erase.mpr
          ⟨fun h => T.fresh e (h ▸ hmem), hu e he hmem⟩
    have hwire := hb.toRun.subset (wire_mem_raw (some e))
    refine ⟨_, (hb.add hprev hwire).weaken (Finset.card_erase_add_one he).le, ?_⟩
    intro d hd
    by_cases h : d = e
    · subst d
      rw [pathForm_tip]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hsum d (Finset.mem_erase.mpr ⟨h, hd⟩))

/-- Moving up from a branch absent from the target removes one mismatch. -/
private theorem gap_up {e : E} {p : Finset E} (he : e ∉ p) :
    gap (T.before e) p + 1 = gap (T.tip e) p := by
  have h₁ : T.tip e \ p = insert e (T.before e \ p) := by
    ext d
    by_cases hd : d = e <;> simp [Rooted.tip, hd, he]
  have h₂ : p \ T.tip e = p \ T.before e := by
    ext d
    by_cases hd : d = e <;> simp [Rooted.tip, hd, he]
  have h₃ : e ∉ T.before e \ p := fun h => T.fresh e (Finset.mem_sdiff.mp h).1
  rw [gap, gap, h₁, h₂, Finset.card_insert_of_notMem h₃]
  omega

/-- Whenever the destination differs from the current vertex, there is an
adjacent vertex one unit closer to it. The corresponding edge input is added
on the way down and subtracted on the way up. -/
private theorem route_next {p c : Finset E} (hp : T.Vertex p) (hc : T.Vertex c)
    (hne : 0 < gap c p) (ha : raw K (Option E) ⊆ A) (hr : SignedRun A n B)
    (hx : pathForm K c ∈ B) :
    ∃ z D, T.Vertex z ∧ gap z p + 1 = gap c p ∧ SignedRun A (n+1) D ∧
      pathForm K z ∈ D := by
  have hw (e : E) := hr.toRun.subset (ha (wire_mem_raw (some e)))
  by_cases hsub : c ⊆ p
  · have hcard := gap_of_subset hsub
    obtain ⟨z, hz, hzp, hzc⟩ := Rooted.prefix_of_card hp (c.card+1) (by omega)
    have hgap := gap_of_subset hzp
    have hcz : c ⊆ z := (Rooted.comparable hc hz hp hsub hzp).resolve_right
      (fun hs => by have := Finset.card_le_card hs; omega)
    rcases hz with rfl | ⟨e, rfl⟩
    · simp at hzc
    have hlt : c ⊂ T.tip e := ⟨hcz, fun hs => by have := Finset.card_le_card hs; omega⟩
    have hc' : c = T.before e := by
      apply Finset.eq_of_subset_of_card_le (Rooted.strict_prefix hc hlt)
      rw [Rooted.tip, Finset.card_insert_of_notMem (T.fresh e)] at hzc
      omega
    refine ⟨T.tip e, _, .inr ⟨e, rfl⟩, by omega, hr.add hx (hw e), ?_⟩
    rw [pathForm_tip, hc']
    exact Set.mem_insert _ _
  · rcases hc with rfl | ⟨e, rfl⟩
    · exact (hsub (Finset.empty_subset _)).elim
    have he : e ∉ p := fun h => hsub (Rooted.tip_subset hp h)
    refine ⟨T.before e, _, T.parent e, gap_up he, hr.sub hx (hw e), ?_⟩
    rw [pathForm_tip, add_sub_cancel_right]
    exact Set.mem_insert _ _

private theorem route {p c : Finset E} {g ε : ℕ} (hp : T.Vertex p) (hc : T.Vertex c)
    (ha : raw K (Option E) ⊆ A) (hr : SignedRun A n B) (hx : pathForm K c ∈ B)
    (hd : gap c p ≤ g + ε) :
    ∃ z D, T.Vertex z ∧ gap z p ≤ ε ∧ SignedRun A (n+g) D ∧ pathForm K z ∈ D := by
  induction g generalizing c n B with
  | zero => exact ⟨c, B, hc, by simpa using hd, hr, hx⟩
  | succ g ih =>
    by_cases h : gap c p ≤ ε
    · exact ⟨c, B, hc, h, hr.weaken (by omega), hx⟩
    obtain ⟨z, D, hz, hgap, hd', hm⟩ := route_next hp hc (by omega) ha hr hx
    rw [show n + (g+1) = n+1+g by omega]
    exact ih hz hd' hm (by omega)

variable [Fintype E] [DecidableEq K]
variable {p : I → Finset E} {s h : ℕ} {g ε : I → ℕ}

/-- A realisation with only signed gates, path-sum exports and path-sum
outputs. Every output has binary coefficients, including a common one. -/
def SignedTwoStage (K : Type*) [Field K] [DecidableEq K] (T : Rooted E)
    (p : I → Finset E) (s h : ℕ) (g ε : I → ℕ) : Prop :=
  ∃ P, SignedRun (raw K (Option E)) h P ∧
    ∃ X : Finset (Option E → K), X.card ≤ s ∧ (↑X : Set _) ⊆ P ∧
      (∀ x ∈ X, ∃ c, T.Vertex c ∧ x = pathForm K c) ∧
      ∀ i, ∃ A, SignedRun (raw K (Option E) ∪ ↑X) (g i) A ∧
        ∃ z, T.Vertex z ∧ pathForm K z ∈ A ∧ gap z (p i) ≤ ε i

theorem SignedTwoStage.toTwoStage (hc : SignedTwoStage K T p s h g ε) :
    TwoStage K p s h g ε := by
  obtain ⟨P, hr, X, hs, hx, _, hout⟩ := hc
  refine ⟨P, hr.toRun, X, hs, hx, ?_⟩
  intro i
  obtain ⟨A, ha, z, _, hz, hd⟩ := hout i
  refine ⟨A, ha.toRun, pathForm K z, hz, ?_⟩
  change errors (p i) (incidence K z) + (if (1 : K) = 1 then 0 else 1) ≤ _
  simpa [errors_incidence] using hd

/-- The selected centers yield a signed realisation of all row budgets.
The prelude shares prefixes even at vertices that are not exported. -/
theorem signedTwoStage_of_centers (K : Type*) [Field K] [DecidableEq K]
    (hp : ∀ i, T.Vertex (p i)) {C : Finset (Finset E)}
    (hc : ∀ c ∈ C, T.Vertex c ∧ c ≠ ∅)
    (hs : C.card ≤ s) (hh : (C.biUnion id).card ≤ h)
    (hd : ∀ i, ∃ c ∈ insert ∅ C, gap c (p i) ≤ g i + ε i) :
    SignedTwoStage K T p s h g ε := by
  have hclosed : ∀ e ∈ C.biUnion id, T.before e ⊆ C.biUnion id := by
    intro e he d hd
    obtain ⟨c, hmem, he⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr
      ⟨c, hmem, Rooted.tip_subset (hc c hmem).1 he (Finset.mem_insert_of_mem hd)⟩
  obtain ⟨P, hr, hsum⟩ := build_prelude K T _ hclosed
  let X := C.image (pathForm K)
  refine ⟨P, hr.weaken hh, X, Finset.card_image_le.trans hs, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, hm, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨e, rfl⟩ := (hc c hm).1.resolve_left (hc c hm).2
    exact hsum e (Finset.mem_biUnion.mpr ⟨_, hm, Finset.mem_insert_self ..⟩)
  · intro x hx
    obtain ⟨c, hm, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨c, (hc c hm).1, rfl⟩
  · intro i
    obtain ⟨c, hm, hgap⟩ := hd i
    let A := raw K (Option E) ∪ (↑X : Set _)
    have hmem : T.Vertex c ∧ pathForm K c ∈ A := by
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact ⟨.inl rfl, Or.inl root_mem⟩
      · exact ⟨(hc c hm).1, Or.inr (Finset.mem_image_of_mem _ hm)⟩
    obtain ⟨z, D, hz, he, hrun, hy⟩ :=
      route (hp i) hmem.1 (show raw K (Option E) ⊆ A from Set.subset_union_left)
        SignedRun.start hmem.2 hgap
    exact ⟨D, by simpa using hrun, z, hz, hy, he⟩

/-- Sufficiency in Theorem 3.1. -/
theorem twoStage_of_centers (K : Type*) [Field K] [DecidableEq K]
    (hp : ∀ i, T.Vertex (p i)) {C : Finset (Finset E)}
    (hc : ∀ c ∈ C, T.Vertex c ∧ c ≠ ∅)
    (hs : C.card ≤ s) (hh : (C.biUnion id).card ≤ h)
    (hd : ∀ i, ∃ c ∈ insert ∅ C, gap c (p i) ≤ g i + ε i) :
    TwoStage K p s h g ε :=
  (signedTwoStage_of_centers K hp hc hs hh hd).toTwoStage

end MCCTheory.Circuit
