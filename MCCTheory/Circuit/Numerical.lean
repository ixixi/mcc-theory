module

public import MCCTheory.Circuit.Characterization
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum

/-! The two-row numerical boundary example. The inputs in order are
`none`, `some false`, `some true`. The two rows have lengths two and three. -/

@[expose] public section
noncomputable section
namespace MCCTheory.Circuit.Numerical
open Finset MCCTheory.Tree

def rows : Bool → Finset Bool
  | false => {false}
  | true => {true, false}

def target (i : Bool) := pathForm ℝ (rows i)

/-- Fix one export slot, two prelude gates and zero gates in each private run.
The output forms are explicit so we can measure their real errors. -/
def Realizes (y : Bool → Option Bool → ℝ) : Prop :=
  ∃ P, Run (raw ℝ (Option Bool)) 2 P ∧
    ∃ X : Finset (Option Bool → ℝ), X.card ≤ 1 ∧ (↑X : Set _) ⊆ P ∧
      ∀ i, ∃ A, Run (raw ℝ (Option Bool) ∪ ↑X) 0 A ∧ y i ∈ A

def squaredError (y : Bool → Option Bool → ℝ) : ℝ :=
  ∑ i, ∑ j, (y i j - target i j) ^ 2

/-- Both rows read the same export `x₀ + x₁ + x₂ / 2`. -/
def halfRow : Option Bool → ℝ :=
  (wire ℝ none + wire ℝ (some false)) + (1 / 2 : ℝ) • wire ℝ (some true)

theorem half_feasible : Realizes (fun _ => halfRow) := by
  classical
  have h₁ := (Run.start (A := raw ℝ (Option Bool))).gate
    (wire_mem_raw none) (wire_mem_raw (some false)) 1 1
  simp only [one_smul] at h₁
  have h₂ := h₁.gate (Set.mem_insert _ _) (h₁.subset (wire_mem_raw (some true))) 1 (1 / 2)
  simp only [one_smul] at h₂
  refine ⟨_, h₂, {halfRow}, by simp, ?_, fun i => ⟨_, .start, Or.inr ?_⟩⟩
  · rw [coe_singleton, Set.singleton_subset_iff]
    exact Set.mem_insert _ _
  · exact mem_singleton_self _

theorem half_error : squaredError (fun _ => halfRow) = 1 / 2 := by
  norm_num [squaredError, Fintype.sum_bool, Fintype.sum_option, halfRow, wire, target,
    pathForm, incidence, rows]

private def line : Rooted Bool where
  before e := if e then {false} else ∅
  fresh e := by cases e <;> decide
  parent e := by
    cases e
    · exact Or.inl rfl
    · exact Or.inr ⟨false, rfl⟩

/-- The two distinct positive-depth rows form a packing of size two at
radius zero, so no one-slot program can realize both target forms. -/
theorem target_infeasible : ¬ Realizes target := by
  rintro ⟨P, hp, X, hx, hs, hrows⟩
  have hc : TwoStage ℝ rows 1 2 0 0 := by
    refine ⟨P, hp, X, hx, hs, fun i => ?_⟩
    obtain ⟨A, hA, hy⟩ := hrows i
    exact ⟨A, hA, _, hy, by simp [target, pathForm, errors]⟩
  have hv : ∀ i, line.Vertex (rows i) := by
    intro i
    cases i
    · exact Or.inr ⟨false, rfl⟩
    · exact Or.inr ⟨true, rfl⟩
  have hpack : Packed rows (fun _ => 0) univ := by
    unfold Packed
    decide
  have h := hc.export_bound hv hpack
  simp at h

private theorem target_binary (i : Bool) (j : Option Bool) : target i j = 0 ∨ target i j = 1 := by
  cases j with
  | none => exact .inr rfl
  | some e => by_cases he : e ∈ rows i <;> simp [target, pathForm, incidence, he]

/-- Binary outputs at the same budgets incur squared error at least one.
No restriction is placed on intermediate coefficients. -/
theorem binary_lower {y : Bool → Option Bool → ℝ} (hy : Realizes y)
    (hb : ∀ i j, y i j = 0 ∨ y i j = 1) : 1 ≤ squaredError y := by
  by_contra! h
  apply target_infeasible
  suffices y = target by rwa [← this]
  funext i j
  have ht : (y i j - target i j) ^ 2 < 1 :=
    lt_of_le_of_lt ((single_le_sum (fun z _ => sq_nonneg (y i z - target i z)) (mem_univ j)).trans
      (single_le_sum (fun r _ => sum_nonneg fun z _ => sq_nonneg (y r z - target r z))
        (mem_univ i))) h
  rcases hb i j with h₁ | h₁ <;> rcases target_binary i j with h₂ | h₂ <;>
    norm_num [h₁, h₂] at ht <;> norm_num [h₁, h₂]

end MCCTheory.Circuit.Numerical
end
