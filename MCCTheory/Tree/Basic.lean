module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Field.Defs

/-! A rooted tree with one distinct input per edge. A vertex is represented
by the set of edges on its root path. The empty path is the root. -/

@[expose] public section
namespace MCCTheory

/-- Binary coefficients on the edge coordinates of a path. -/
def incidence {E : Type*} [DecidableEq E] (K : Type*) [Zero K] [One K]
    (p : Finset E) (e : E) : K := if e ∈ p then 1 else 0

/-- Number of coefficient mismatches with the edge-only target. -/
def errors {E K : Type*} [DecidableEq E] [Fintype E] [Zero K] [One K] [DecidableEq K]
    (p : Finset E) (q : E → K) : ℕ :=
  (Finset.univ.filter fun e => q e ≠ incidence K p e).card

namespace Tree

/-- For each edge the path to its upper endpoint is either empty or the path
ending at a previous edge. Freshness forces strict descent in cardinality. -/
structure Rooted (E : Type*) [DecidableEq E] where
  before : E → Finset E
  fresh : ∀ e, e ∉ before e
  parent : ∀ e, before e = ∅ ∨ ∃ d, before e = insert d (before d)

variable {E : Type*} [DecidableEq E]

/-- The vertex at the lower end of an edge. -/
def Rooted.tip (T : Rooted E) (e : E) := insert e (T.before e)

/-- The root or a path ending at an edge. -/
def Rooted.Vertex (T : Rooted E) (p : Finset E) : Prop :=
  p = ∅ ∨ ∃ e, p = T.tip e

/-- Number of edges traversed going up to the common prefix and back down. -/
def gap (p q : Finset E) : ℕ := (p \ q).card + (q \ p).card

theorem Rooted.vertex_induction {T : Rooted E} {P : Finset E → Prop}
    (root : P ∅) (step : ∀ e, P (T.before e) → P (T.tip e))
    {p : Finset E} (hp : T.Vertex p) : P p := by
  induction p using Finset.strongInductionOn with
  | _ p ih =>
    rcases hp with rfl | ⟨e, rfl⟩
    · exact root
    · exact step e (ih _ (Finset.ssubset_insert (T.fresh e)) (T.parent e))

end Tree
end MCCTheory
