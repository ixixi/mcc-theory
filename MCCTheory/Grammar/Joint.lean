module

public import MCCTheory.Grammar.Cells
public import MCCTheory.Grammar.Frontier

/-!
Composition of grammar optimization with library selection. The right-hand
side of the optimization ranges over actual emissions and spellings. A
fallback may always be used, even when all grammar alternatives exceed a cap.
-/

@[expose] public section
namespace MCCTheory.Grammar
open Finset Frontier

structure Task (α δ C : Type*) where
  grammar : Expr α δ C
  tokens : ℕ
  cap : δ → ℕ
  tokenCost : ℕ → C
  fallback : C

variable {α δ C ι β : Type*} [DecidableEq α] [DecidableEq β]
  [AddCommMonoid C] [LinearOrder C] [Fintype δ]
  (eligible : ι → Finset β) (word : β → List α) (task : ι → Task α δ C)

/-- Different names can have the same expansion. They still consume distinct slots. -/
noncomputable def quoteTask (i : ι) (S : Finset β) : C :=
  taskCost (S.image word) (task i).grammar (task i).tokens (task i).cap
    (task i).tokenCost (task i).fallback

/-- Semantic cost of a sequence of tasks with one fixed library. Each job is
allowed a separate derivation and parse or its fallback. -/
inductive Realized (L : Finset β) : List ι → C → Prop
  | nil : Realized L [] 0
  | cons {i js a b} (plan : a = (task i).fallback ∨
        feasible ((L ∩ eligible i).image word) (task i).grammar (task i).tokens
          (task i).cap (task i).tokenCost a)
      (rest : Realized L js b) : Realized L (i :: js) (a + b)

variable [AddLeftMono C]

theorem local_sum_isLeast (L : Finset β) (js : List ι) :
    IsLeast {c | Realized eligible word task L js c}
      (js.map fun i => quoteTask word task i (L ∩ eligible i)).sum := by
  induction js with
  | nil =>
    constructor
    · exact .nil
    · intro c hc
      cases hc
      exact le_rfl
  | cons i js ih =>
    have h := taskCost_isLeast ((L ∩ eligible i).image word) (task i).grammar
      (task i).tokens (task i).cap (task i).tokenCost (task i).fallback
    constructor
    · exact .cons h.1 ih.1
    · intro c hc
      cases hc with
      | cons ha hb => exact add_le_add (h.2 ha) (ih.2 hb)

/-- The frontier recurrence with the local table as oracle attains the minimum
over all libraries, productions, resource allocations and parses. -/
theorem joint_isLeast (price : β → C) (jobs : List ι) (k : ℕ) :
    IsLeast {v | ∃ L ⊆ names eligible jobs, L.card ≤ k ∧
      ∃ c, Realized eligible word task L jobs c ∧ v = (∑ a ∈ L, price a) + c}
      (solve eligible price (quoteTask word task) jobs ∅ ∅ k) := by
  have h := solve_isLeast eligible price (quoteTask word task) jobs k
  constructor
  · obtain ⟨L, hL, hk, he⟩ := h.1
    exact ⟨L, hL, hk, _, (local_sum_isLeast eligible word task L jobs).1, he.symm⟩
  · rintro _ ⟨L, hL, hk, c, hc, rfl⟩
    exact (h.2 ⟨L, hL, hk, rfl⟩).trans
      (add_le_add le_rfl ((local_sum_isLeast eligible word task L jobs).2 hc))

end MCCTheory.Grammar
