module

public import MCCTheory.Circuit.Machine
public import Mathlib.Data.Fintype.Sets

/-!
Delete any set of noncommon columns, or add them back. Both operations
preserve both shared budgets and every row's allowance of coefficient errors.
The smaller machine has only the retained inputs and the common input.
-/

@[expose] public section
namespace MCCTheory.Circuit
open Finset

variable {E F I K : Type*} [Field K]
variable {k h : ℕ} {g ε : I → ℕ}

/-- Replaying a run under a linear transformation of coefficient vectors. -/
private theorem run_transfer {A B : Set (E → K)} {A' : Set (F → K)}
    (f : (E → K) → (F → K))
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (a : K) x, f (a • x) = a • f x)
    (hs : ∀ x ∈ A, f x ∈ A') (hr : Run A h B) :
    ∃ B', Run A' h B' ∧ ∀ y ∈ B, f y ∈ B' := by
  induction hr with
  | start => exact ⟨_, .start, hs⟩
  | gate _ hx hy a b ih =>
    obtain ⟨U, hu, hmem⟩ := ih
    refine ⟨_, hu.gate (hmem _ hx) (hmem _ hy) a b, ?_⟩
    rintro _ (rfl | hz)
    · rw [hadd, hsmul, hsmul]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hmem _ hz)
  | scale _ hx a ih =>
    obtain ⟨U, hu, hmem⟩ := ih
    refine ⟨_, hu.scale (hmem _ hx) a, ?_⟩
    rintro _ (rfl | hz)
    · rw [hsmul]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hmem _ hz)
  | weaken _ hle ih =>
    obtain ⟨U, hu, hmem⟩ := ih
    exact ⟨U, hu.weaken hle, hmem⟩

variable [DecidableEq E] [DecidableEq F] [DecidableEq K] [Fintype E] [Fintype F] {p : I → Finset E}

private theorem transfer {p' : I → Finset F}
    (f : (Option E → K) → (Option F → K))
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (a : K) x, f (a • x) = a • f x)
    (hraw : ∀ x ∈ raw K (Option E), f x ∈ raw K (Option F))
    (hcommon : ∀ y, f y none = y none)
    (herr : ∀ i y, errors (p' i) (fun e => f y (some e)) ≤ errors (p i) (fun e => y (some e)))
    (hc : TwoStage K p k h g ε) : TwoStage K p' k h g ε := by
  obtain ⟨P, hp, X, hx, hs, hrow⟩ := hc
  obtain ⟨P', hp', hf⟩ := run_transfer f hadd hsmul hraw hp
  refine ⟨P', hp', X.image f, card_image_le.trans hx, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hmem, rfl⟩ := mem_image.mp hz
    exact hf _ (hs hmem)
  · intro i
    obtain ⟨B, hb, y, hy, he⟩ := hrow i
    have hseed : ∀ x ∈ raw K (Option E) ∪ (X : Set _),
        f x ∈ raw K (Option F) ∪ (↑(X.image f) : Set _) := by
      rintro x (hr | hm)
      · exact Or.inl (hraw _ hr)
      · exact Or.inr (mem_image_of_mem _ hm)
    obtain ⟨B', hb', hm⟩ := run_transfer f hadd hsmul hseed hb
    refine ⟨B', hb', f y, hm _ hy, ?_⟩
    rw [hcommon]
    exact (Nat.add_le_add_right (herr i y) _).trans he

/-- Deleting columns `D` changes the input type to their complement. -/
def deleteColumns (p : I → Finset E) (D : Finset E) (i : I) : Finset {e // e ∉ D} :=
  univ.filter fun e => e.val ∈ p i

@[simp] theorem mem_deleteColumns {D : Finset E} {i : I} {e : {e // e ∉ D}} :
    e ∈ deleteColumns p D i ↔ e.val ∈ p i := by simp [deleteColumns]

/-- Setting deleted inputs to zero cannot increase gate, export or error counts. -/
theorem TwoStage.project (hc : TwoStage K p k h g ε) (D : Finset E) :
    TwoStage K (deleteColumns p D) k h g ε := by
  let f (y : Option E → K) (o : Option {e // e ∉ D}) := y (o.map Subtype.val)
  refine transfer f (fun _ _ => rfl) (fun _ _ => rfl) ?_ (fun _ => rfl) ?_ hc
  · rintro _ (rfl | ⟨o, rfl⟩)
    · exact zero_mem_raw
    cases o with
    | none =>
      have : f (wire K none) = wire K none := by
        funext o
        cases o <;> simp [f, wire]
      rw [this]
      exact wire_mem_raw _
    | some e =>
      by_cases he : e ∈ D
      · have : f (wire K (some e)) = 0 := by
          funext o
          cases o with
          | none => simp [f, wire]
          | some a =>
            have hne : a.val ≠ e := fun h => a.property (h.symm ▸ he)
            simp [f, wire, hne]
        rw [this]
        exact zero_mem_raw
      · have : f (wire K (some e)) = wire K (some ⟨e, he⟩) := by
          funext o
          cases o <;> simp [f, wire, Subtype.ext_iff]
        rw [this]
        exact wire_mem_raw _
  · intro i y
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro e he
    exact mem_filter.mpr ⟨mem_univ _, by simpa [f, incidence] using (mem_filter.mp he).2⟩

/-- Zero-extend a program on a smaller set of inputs. -/
theorem TwoStage.extendZeros {D : Finset E} (hc : TwoStage K (deleteColumns p D) k h g ε) :
    TwoStage K (fun i => p i \ D) k h g ε := by
  let f (y : Option {e // e ∉ D} → K) : Option E → K
    | none => y none
    | some e => if he : e ∈ D then 0 else y (some ⟨e, he⟩)
  refine transfer f ?_ ?_ ?_ (fun _ => rfl) ?_ hc
  · intro x y
    funext o
    cases o with
    | none => rfl
    | some e => by_cases he : e ∈ D <;> simp [f, he]
  · intro a x
    funext o
    cases o with
    | none => rfl
    | some e => by_cases he : e ∈ D <;> simp [f, he]
  · rintro _ (rfl | ⟨o, rfl⟩)
    · have : f 0 = 0 := by
        funext o
        cases o with
        | none => rfl
        | some e => by_cases he : e ∈ D <;> simp [f, he]
      rw [this]
      exact zero_mem_raw
    · have : f (wire K o) = wire K (o.map Subtype.val) := by
        funext z
        cases z with
        | none => cases o <;> simp [f, wire]
        | some e =>
          cases o with
          | none => by_cases he : e ∈ D <;> simp [f, wire, he]
          | some a =>
            by_cases he : e ∈ D
            · have hne : e ≠ a.val := fun h => a.property (h ▸ he)
              simp [f, wire, he, hne]
            · simp [f, wire, he, Subtype.ext_iff]
      rw [this]
      exact wire_mem_raw _
  · intro i y
    unfold errors
    rw [← card_image_of_injective _ (Subtype.val_injective (p := fun e => e ∉ D))]
    apply card_le_card
    intro e he
    by_cases hd : e ∈ D
    · simp [f, hd, incidence] at he
    · exact mem_image.mpr ⟨⟨e, hd⟩, by simpa [f, hd, incidence] using he, rfl⟩

private def addTerms (S : Finset E) (y : Option E → K) : Option E → K
  | none => y none
  | some e => y (some e) + incidence K S e

omit [DecidableEq K] [Fintype E] in
private theorem Run.addTerms_mem {A B : Set (Option E → K)} {y : Option E → K}
    (hr : Run A h B) (hy : y ∈ B) (hw : raw K (Option E) ⊆ A) (S : Finset E) :
    ∃ B', Run A (h + S.card) B' ∧ addTerms S y ∈ B' := by
  induction S using Finset.induction_on with
  | empty =>
    have he : addTerms ∅ y = y := by
      funext o
      cases o <;> simp [addTerms, incidence]
    exact ⟨B, by simpa, he.symm ▸ hy⟩
  | @insert e S he ih =>
    obtain ⟨B', hb, hm⟩ := ih
    have ha := hb.gate hm (hb.subset (hw (wire_mem_raw (some e)))) 1 1
    have ht : addTerms (insert e S) y = addTerms S y + wire K (some e) := by
      funext o
      cases o with
      | none => simp [addTerms, wire]
      | some i => by_cases hi : i = e <;> simp [addTerms, wire, incidence, hi, he]
    rw [card_insert_of_notMem he, ← Nat.add_assoc, ht]
    simp only [one_smul] at ha
    exact ⟨_, ha, Set.mem_insert _ _⟩

/-- Every row can be computed from direct wires, with no prelude. -/
theorem unshared (K : Type*) [Field K] [DecidableEq K] (p : I → Finset E) :
    TwoStage K p 0 0 (fun i => (p i).card) 0 := by
  refine ⟨_, .start, ∅, by simp, by simp, fun i => ?_⟩
  let A := raw K (Option E) ∪ (↑(∅ : Finset (Option E → K)) : Set _)
  have hw : raw K (Option E) ⊆ A := Set.subset_union_left
  obtain ⟨B, hr, hm⟩ := (Run.start (A := A)).addTerms_mem (hw (wire_mem_raw none)) hw (p i)
  refine ⟨B, by simpa only [zero_add] using hr, _, hm, ?_⟩
  simp [errors, addTerms, wire]

/-- Extend a core computation and restore the deleted ones with direct wires.
Each extra private gate corrects one missing term, over any field. -/
theorem TwoStage.restore {D : Finset E} (hc : TwoStage K (deleteColumns p D) k h g ε) :
    TwoStage K p k h (fun i => g i + (p i ∩ D).card) ε := by
  obtain ⟨P, hp, X, hx, hs, hrow⟩ := hc.extendZeros
  refine ⟨P, hp, X, hx, hs, fun i => ?_⟩
  obtain ⟨B, hb, y, hy, he⟩ := hrow i
  obtain ⟨B', hb', hm⟩ := hb.addTerms_mem hy Set.subset_union_left (p i ∩ D)
  refine ⟨B', hb', _, hm, ?_⟩
  refine le_trans (Nat.add_le_add_right ?_ _) he
  apply card_le_card
  intro e hmem
  by_cases h₁ : e ∈ p i <;> by_cases h₂ : e ∈ D <;>
    simpa [addTerms, incidence, h₁, h₂] using hmem

end MCCTheory.Circuit
