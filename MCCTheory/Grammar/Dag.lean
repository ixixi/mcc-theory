module

public import MCCTheory.Grammar.Cells

/-!
A topological list of grammar nodes. Each reference is an index in the
previous list. There is no need to build an expression for every reference
when filling tables. The unfolded syntax supplies the specification.
-/

@[expose] public section
namespace MCCTheory.Grammar
open Finset

inductive Node (α δ C : Type*) (n : ℕ) where
  | sym (x : Option α)
  | pay (d : δ → ℕ) (c : C)
  | alt (l r : Fin n)
  | cat (l r : Fin n)

inductive Dag (α δ C : Type*) : ℕ → Type _ where
  | empty : Dag α δ C 0
  | add {n} (prefixDag : Dag α δ C n) (node : Node α δ C n) : Dag α δ C (n+1)

variable {α δ C : Type*} {n : ℕ}

def Node.syntaxTree (E : Fin n → Expr α δ C) : Node α δ C n → Expr α δ C
  | .sym x => .sym x
  | .pay e a => .pay e a
  | .alt l r => .alt (E l) (E r)
  | .cat l r => .cat (E l) (E r)

def Dag.expand : {m : ℕ} → Dag α δ C m → Fin m → Expr α δ C
  | _, .empty => Fin.elim0
  | _, .add p b => Fin.cases (b.syntaxTree p.expand) p.expand

variable [AddCommMonoid C] [LinearOrder C] [DecidableEq α] [Fintype δ]
  (D : Finset (List α))

open Classical in
/-- One new table using only references to earlier tables. -/
noncomputable def Node.eval (V : Fin n → Table α δ C) : Node α δ C n → Table α δ C
  | .sym x => cells D (.sym x)
  | .pay e a => cells D (.pay e a)
  | .alt l r => fun s t k d => best (V l s t k d ∪ V r s t k d)
  | .cat l r => fun s t k d =>
      best ((splits D k d).biUnion fun z =>
        plusCosts (V l s z.1 z.2.1 z.2.2)
          (V r z.1 t (k - z.2.1) (fun i => d i - z.2.2 i)))

noncomputable def Dag.eval : {m : ℕ} → Dag α δ C m → Fin m → Table α δ C
  | _, .empty => Fin.elim0
  | _, .add p b => Fin.cases (b.eval D p.eval) p.eval

theorem Dag.eval_eq_cells (p : Dag α δ C n) (i : Fin n) :
    p.eval D i = cells D (p.expand i) := by
  induction p with
  | empty => exact Fin.elim0 i
  | add p b ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [Dag.eval, Dag.expand, Fin.cases_zero]
      cases b with
      | sym | pay => rfl
      | alt | cat =>
        funext s t k d
        simp only [Node.eval, Node.syntaxTree, ih]
        rw [cells]
    | succ j => simpa only [Dag.eval, Dag.expand, Fin.cases_succ] using ih j

/-- Finite index set for tables with bounded tokens and resources. -/
noncomputable def keys (nodes K : ℕ) (cap : δ → ℕ) :=
  (range nodes) ×ˢ ((states D ×ˢ states D) ×ˢ (range (K+1) ×ˢ box cap))

theorem keys_card (nodes K : ℕ) (cap : δ → ℕ) :
    (keys D nodes K cap).card ≤
      nodes * ((1 + ∑ w ∈ D, w.length)^2 * ((K+1) * ∏ i, (cap i + 1))) := by
  simp only [keys, card_product, card_range, pow_two]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (states_card D) (states_card D))
    (Nat.mul_le_mul_left _ (box_card cap)))

end MCCTheory.Grammar
