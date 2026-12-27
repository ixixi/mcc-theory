module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Union

/-!
A parser state is the unconsumed suffix of a token. Equal suffixes can share
a state. A separator is a zero-cost transition available only at the boundary.
-/

@[expose] public section
namespace MCCTheory.Grammar
open Finset
variable {α : Type*} {D : Finset (List α)}

/-- Literal interpretation of an entire output. Tokens cannot cross a separator. -/
inductive Spell (D : Finset (List α)) : List (Option α) → ℕ → Prop
  | nil : Spell D [] 0
  | sep {w n} (h : Spell D w n) : Spell D (none :: w) n
  | unit {w n} (x : α) (h : Spell D w n) : Spell D (some x :: w) (n+1)
  | call {w n x xs} (hx : x :: xs ∈ D) (h : Spell D w n) :
      Spell D (some x :: (xs.map some ++ w)) (n+1)

/-- A new call is charged on its first transition. -/
inductive Step (D : Finset (List α)) : List α → Option α → List α → ℕ → Prop
  | sep : Step D [] none [] 0
  | unit (x) : Step D [] (some x) [] 1
  | call {x xs} (hx : x :: xs ∈ D) : Step D [] (some x) xs 1
  | more (x xs) : Step D (x :: xs) (some x) xs 0

/-- A run on a fragment, with both endpoints visible. -/
inductive Run (D : Finset (List α)) :
    List α → List (Option α) → List α → ℕ → Prop
  | nil (s) : Run D s [] s 0
  | cons {s t u x w a b} (h : Step D s x t a) (rest : Run D t w u b) :
      Run D s (x :: w) u (a+b)

variable {s t u : List α} {w v : List (Option α)} {n m : ℕ}

/-- Splitting a grammar production retains a possibly unfinished call. -/
theorem run_append_iff :
    Run D s (w ++ v) t n ↔ ∃ u a b, Run D s w u a ∧ Run D u v t b ∧ n = a + b := by
  induction w generalizing s n with
  | nil =>
    constructor
    · intro h
      exact ⟨s, 0, n, .nil _, h, (zero_add _).symm⟩
    · rintro ⟨u, a, b, hu, hv, rfl⟩
      cases hu
      simpa using hv
  | cons x w ih =>
    constructor
    · intro h
      cases h with
      | cons hs hr =>
        obtain ⟨u, a, b, hw, hv, rfl⟩ := ih.mp hr
        exact ⟨u, _, b, .cons hs hw, hv, (add_assoc ..).symm⟩
    · rintro ⟨u, a, b, hu, hv, rfl⟩
      cases hu with
      | cons hs hr =>
        rw [List.cons_append, add_assoc]
        exact .cons hs (ih.mpr ⟨u, _, b, hr, hv, rfl⟩)

theorem run_one_iff {x : Option α} : Run D s [x] t n ↔ Step D s x t n := by
  constructor
  · intro h
    cases h with
    | cons hs hr => cases hr; exact hs
  · intro h
    exact .cons h (.nil _)

private theorem discharge (s : List α) (h : Run D [] w [] n) :
    Run D s (s.map some ++ w) [] n := by
  induction s with
  | nil => exact h
  | cons x xs ih =>
    simpa only [List.map_cons, List.cons_append, zero_add] using Run.cons (.more x xs) ih

private theorem extract {xs : List α} (h : Run D xs w [] n) :
    ∃ v, w = xs.map some ++ v ∧ Spell D v n := by
  generalize hz : ([] : List α) = t at h
  induction h with
  | nil s =>
    subst s
    exact ⟨[], rfl, .nil⟩
  | @cons s t u x w a b hs _ ih =>
    obtain ⟨v, hv, hp⟩ := ih hz
    subst w
    cases hs with
    | sep => exact ⟨_, rfl, by simpa using Spell.sep hp⟩
    | unit x => exact ⟨_, rfl, by simpa [add_comm] using Spell.unit x hp⟩
    | call hx => exact ⟨_, rfl, by simpa [add_comm] using Spell.call hx hp⟩
    | more x xs => exact ⟨v, rfl, by simpa using hp⟩

/-- Boundary-to-boundary runs and literal parses have exactly the same costs. -/
theorem run_iff_spell : Run D [] w [] n ↔ Spell D w n := by
  constructor
  · intro h
    obtain ⟨v, rfl, hp⟩ := extract h
    exact hp
  · intro h
    induction h with
    | nil => exact .nil _
    | sep _ ih => simpa using Run.cons .sep ih
    | unit x _ ih => simpa [add_comm] using Run.cons (.unit x) ih
    | @call _ _ x xs hx _ ih =>
      simpa [add_comm] using Run.cons (.call hx) (discharge xs ih)

variable [DecidableEq α]

/-- All proper suffixes of a word, including the empty suffix for nonempty words. -/
def suffixes : List α → Finset (List α)
  | [] => ∅
  | _ :: xs => insert xs (suffixes xs)

/-- State space before minimization. -/
def states (D : Finset (List α)) := insert [] (D.biUnion suffixes)

theorem states_card (D : Finset (List α)) :
    (states D).card ≤ 1 + ∑ w ∈ D, w.length := by
  have h (w : List α) : (suffixes w).card ≤ w.length := by
    induction w with
    | nil => simp [suffixes]
    | cons x xs ih =>
      rw [suffixes, List.length_cons]
      exact (card_insert_le ..).trans (Nat.succ_le_succ ih)
  rw [add_comm]
  exact (card_insert_le ..).trans (Nat.succ_le_succ (card_biUnion_le.trans
    (sum_le_sum fun w _ => h w)))

theorem Step.closed {x : Option α} (h : Step D s x t n) (hs : s ∈ states D) :
    t ∈ states D := by
  cases h with
  | sep | unit => exact mem_insert_self ..
  | call hw => exact mem_insert_of_mem (mem_biUnion.mpr ⟨_, hw, by simp [suffixes]⟩)
  | more x xs =>
    obtain ⟨z, hz, h⟩ := mem_biUnion.mp ((mem_insert.mp hs).resolve_left (by simp))
    refine mem_insert_of_mem (mem_biUnion.mpr ⟨z, hz, ?_⟩)
    clear hz
    induction z with
    | nil => simp [suffixes] at h
    | cons y ys ih =>
      rw [suffixes] at h ⊢
      rcases mem_insert.mp h with rfl | h
      · simp [suffixes]
      · exact mem_insert_of_mem (ih h)

theorem Run.closed (h : Run D s w t n) (hs : s ∈ states D) : t ∈ states D := by
  induction h with
  | nil => exact hs
  | cons he _ ih => exact ih (he.closed hs)

end MCCTheory.Grammar
