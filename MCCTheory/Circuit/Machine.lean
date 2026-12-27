module

public import MCCTheory.Tree.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fintype.Option

/-!
A scalar is represented by its coefficient vector. A run records all forms
available after a finite sequence of operations. Its index is a gate budget.
Keeping the operands models arbitrary fanout. Each private run starts afresh
with the raw inputs and the same chosen set of exported forms.
-/

@[expose] public section
namespace MCCTheory.Circuit

variable {ι I E K : Type*} [Field K]

/-- A direct wire from coordinate `j`. -/
def wire (K : Type*) [Field K] [DecidableEq ι] (j : ι) : ι → K :=
  fun i => if i = j then 1 else 0

/-- The zero form and the direct input wires are free. -/
def raw (K : Type*) [Field K] (ι : Type*) [DecidableEq ι] : Set (ι → K) :=
  insert 0 (Set.range (wire K))

theorem wire_mem_raw [DecidableEq ι] (j : ι) : wire K j ∈ raw K ι :=
  Set.mem_insert_of_mem _ ⟨j, rfl⟩

theorem zero_mem_raw [DecidableEq ι] : (0 : ι → K) ∈ raw K ι :=
  Set.mem_insert _ _

/-- A sequence of two-input linear gates and free scalar multiplications.
The constructor `weaken` allows unused budget. -/
inductive Run (A : Set (ι → K)) : ℕ → Set (ι → K) → Prop
  | start : Run A 0 A
  | gate {n : ℕ} {B : Set (ι → K)} {x y : ι → K}
      (prev : Run A n B) (hx : x ∈ B) (hy : y ∈ B) (a b : K) :
      Run A (n + 1) (insert (a • x + b • y) B)
  | scale {n : ℕ} {B : Set (ι → K)} {x : ι → K}
      (prev : Run A n B) (hx : x ∈ B) (a : K) :
      Run A n (insert (a • x) B)
  | weaken {n m : ℕ} {B : Set (ι → K)}
      (prev : Run A n B) (le : n ≤ m) : Run A m B

variable {A B C D : Set (ι → K)} {n m : ℕ}

theorem Run.subset (h : Run A n B) : A ⊆ B := by
  induction h with
  | start => exact Set.Subset.rfl
  | gate _ _ _ _ _ ih | scale _ _ _ ih => exact ih.trans (Set.subset_insert ..)
  | weaken _ _ ih => exact ih

/-- Execute a second run with any extra forms kept from the first. -/
theorem Run.append (h : Run A n B) (h' : Run C m D) (hc : C ⊆ B) :
    ∃ U, Run A (n + m) U ∧ B ⊆ U ∧ D ⊆ U := by
  induction h' with
  | start => exact ⟨B, h, Set.Subset.rfl, hc⟩
  | gate _ hx hy a b ih =>
    obtain ⟨U, hu, hb, hd⟩ := ih
    exact ⟨_, hu.gate (hd hx) (hd hy) a b, hb.trans (Set.subset_insert ..),
      Set.insert_subset_insert hd⟩
  | scale _ hx a ih =>
    obtain ⟨U, hu, hb, hd⟩ := ih
    exact ⟨_, hu.scale (hd hx) a, hb.trans (Set.subset_insert ..),
      Set.insert_subset_insert hd⟩
  | weaken _ le ih =>
    obtain ⟨U, hu, hb, hd⟩ := ih
    exact ⟨_, hu.weaken (Nat.add_le_add_left le _), hb, hd⟩

variable [DecidableEq E] [Fintype E] [DecidableEq K]

/-- The common coordinate is `none` and an edge input is `some e`. Budgets
`s`, `h`, `g i`, `ε i` count exports, prelude gates, private gates and coefficient
mismatches respectively. A repeated export can be read arbitrarily often. -/
def TwoStage (K : Type*) [Field K] [DecidableEq K] (p : I → Finset E)
    (s h : ℕ) (g ε : I → ℕ) : Prop :=
  ∃ P, Run (raw K (Option E)) h P ∧
    ∃ X : Finset (Option E → K), X.card ≤ s ∧ (↑X : Set _) ⊆ P ∧
      ∀ i, ∃ A, Run (raw K (Option E) ∪ ↑X) (g i) A ∧
        ∃ y ∈ A, errors (p i) (fun e => y (some e)) + (if y none = 1 then 0 else 1) ≤ ε i

end MCCTheory.Circuit
