module

public import MCCTheory.Grammar.Parser
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Group.Pi.Basic

/-!
Local optimization for a binary grammar. An expression can be referenced by
several parents. Its table only uses entries in the two immediate child tables.
A cell has no cost if infeasible, and one attained minimum otherwise.
-/

@[expose] public section
namespace MCCTheory.Grammar
open Finset

/-- Binary concatenation, alternative derivations, one symbol, and a charge
without emission. The latter records resource use at a production. -/
inductive Expr (α δ C : Type*) where
  | sym (x : Option α)
  | pay (d : δ → ℕ) (c : C)
  | alt (left right : Expr α δ C)
  | cat (left right : Expr α δ C)

variable {α δ C : Type*} [AddCommMonoid C]

/-- Semantics before optimization, independent of parsing. -/
inductive Emits : Expr α δ C → List (Option α) → (δ → ℕ) → C → Prop
  | sym (x) : Emits (.sym x) [x] 0 0
  | pay (d c) : Emits (.pay d c) [] d c
  | left {l r w d c} (h : Emits l w d c) : Emits (.alt l r) w d c
  | right {l r w d c} (h : Emits r w d c) : Emits (.alt l r) w d c
  | cat {l r w v d e a b} (hl : Emits l w d a) (hr : Emits r v e b) :
      Emits (.cat l r) (w ++ v) (d + e) (a + b)

variable [LinearOrder C] [DecidableEq α] [Fintype δ]
open Classical in
/-- The possible additive resource counters bounded coordinatewise by d. -/
noncomputable def box (d : δ → ℕ) : Finset (δ → ℕ) :=
  univ.image fun t : (i : δ) → Fin (d i + 1) => fun i => (t i).val

theorem mem_box {d e : δ → ℕ} : e ∈ box d ↔ ∀ i, e i ≤ d i := by
  classical
  constructor
  · intro h
    obtain ⟨t, _, rfl⟩ := mem_image.mp h
    exact fun i => Nat.le_of_lt_succ (t i).isLt
  · intro h
    exact mem_image.mpr ⟨fun i => ⟨e i, Nat.lt_succ_of_le (h i)⟩, mem_univ _, rfl⟩

theorem box_card (d : δ → ℕ) : (box d).card ≤ ∏ i, (d i + 1) := by
  classical
  unfold box
  refine card_image_le.trans ?_
  simp

omit [AddCommMonoid C] in
/-- Keep a least cost if one exists. -/
def best (s : Finset C) : Finset C :=
  if h : s.Nonempty then {s.min' h} else ∅

omit [AddCommMonoid C] in
theorem best_subset (s : Finset C) : best s ⊆ s := by
  unfold best
  split
  · exact singleton_subset_iff.mpr (min'_mem ..)
  · exact empty_subset _

omit [AddCommMonoid C] in
theorem best_le {s : Finset C} {c : C} (hc : c ∈ s) : ∃ a ∈ best s, a ≤ c := by
  have h : s.Nonempty := ⟨c, hc⟩
  exact ⟨s.min' h, by simp [best, h], min'_le _ _ hc⟩

omit [AddCommMonoid C] in
theorem best_card (s : Finset C) : (best s).card ≤ 1 := by
  unfold best
  split <;> simp

omit [AddCommMonoid C] in
private theorem lift_le {s : Finset C} {a c : C} (h : a ≤ c) (hm : a ∈ s) :
    ∃ b ∈ best s, b ≤ c := by
  obtain ⟨b, hb, hle⟩ := best_le hm
  exact ⟨b, hb, hle.trans h⟩

/-- All possible middle parser states and resource splits for a join. -/
noncomputable def splits (D : Finset (List α)) (n : ℕ) (d : δ → ℕ) :=
  states D ×ˢ (range (n+1) ×ˢ box d)

theorem splits_card (D : Finset (List α)) (n : ℕ) (d : δ → ℕ) :
    (splits D n d).card ≤ (1 + ∑ w ∈ D, w.length) * ((n+1) * ∏ i, (d i + 1)) := by
  rw [splits, card_product, card_product, card_range]
  exact Nat.mul_le_mul (states_card D) (Nat.mul_le_mul_left _ (box_card _))

/-- Add the costs of two feasible fragments. -/
def plusCosts (a b : Finset C) := (a ×ˢ b).image fun x => x.1 + x.2

/-- One cell for the entry/exit states and exact counters of each nonterminal. -/
abbrev Table (α δ C : Type*) :=
  List α → List α → ℕ → (δ → ℕ) → Finset C

open Classical in
noncomputable def cells (D : Finset (List α)) : Expr α δ C → Table α δ C
  | .sym x, s, t, n, d => if Step D s x t n ∧ d = 0 then {0} else ∅
  | .pay e c, s, t, n, d => if s = t ∧ n = 0 ∧ e = d then {c} else ∅
  | .alt l r, s, t, n, d => best (cells D l s t n d ∪ cells D r s t n d)
  | .cat l r, s, t, n, d =>
      best ((splits D n d).biUnion fun z =>
        plusCosts (cells D l s z.1 z.2.1 z.2.2)
          (cells D r z.1 t (n - z.2.1) (fun i => d i - z.2.2 i)))
termination_by G _ _ _ _ => G

variable {D : Finset (List α)} {G : Expr α δ C} {s t : List α}
  {n : ℕ} {d : δ → ℕ} {c : C}

/-- The optimizer retains at most one cost per cell. -/
theorem cells_card : (cells D G s t n d).card ≤ 1 := by
  cases G with
  | sym | pay => rw [cells]; split <;> simp
  | alt | cat => rw [cells]; exact best_card _

/-- A retained cost comes from an actual derivation and a compatible parser run. -/
theorem cells_sound (h : c ∈ cells D G s t n d) :
    ∃ w, Emits G w d c ∧ Run D s w t n := by
  induction G generalizing s t n d c with
  | sym x =>
    rw [cells] at h
    split at h
    · next hh =>
      obtain ⟨hr, rfl⟩ := hh
      obtain rfl := mem_singleton.mp h
      exact ⟨_, .sym x, run_one_iff.mpr hr⟩
    · simp at h
  | pay e a =>
    rw [cells] at h
    split at h
    · next hh =>
      obtain ⟨rfl, rfl, rfl⟩ := hh
      obtain rfl := mem_singleton.mp h
      exact ⟨_, .pay _ _, .nil _⟩
    · simp at h
  | alt l r il ir =>
    rw [cells] at h
    rcases mem_union.mp (best_subset _ h) with hl | hr
    · obtain ⟨w, hw, hs⟩ := il hl
      exact ⟨w, .left hw, hs⟩
    · obtain ⟨w, hw, hs⟩ := ir hr
      exact ⟨w, .right hw, hs⟩
  | cat l r il ir =>
    rw [cells] at h
    obtain ⟨⟨u, m, e⟩, hz, hcost⟩ := mem_biUnion.mp (best_subset _ h)
    obtain ⟨_, hme⟩ := mem_product.mp hz
    obtain ⟨hm, he⟩ := mem_product.mp hme
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hcost
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨w, hw, hs⟩ := il ha
    obtain ⟨v, hv, ht⟩ := ir hb
    have hd : e + (fun i => d i - e i) = d := by
      funext i
      exact Nat.add_sub_of_le (mem_box.mp he i)
    exact ⟨w ++ v, hd ▸ Emits.cat hw hv, run_append_iff.mpr
      ⟨u, m, n-m, hs, ht, (Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hm))).symm⟩⟩

variable [AddLeftMono C]

/-- Every derivation with a matching run has an entry at most as expensive.
Neither a spelling of a macro nor a stream need end at a grammar join. -/
theorem cells_complete {w : List (Option α)} (hw : Emits G w d c)
    (hr : Run D s w t n) (hs : s ∈ states D) : ∃ a ∈ cells D G s t n d, a ≤ c := by
  classical
  induction hw generalizing s t n with
  | sym x => exact ⟨0, by simp [cells, run_one_iff.mp hr], le_rfl⟩
  | pay e a =>
    cases hr
    exact ⟨a, by simp [cells], le_rfl⟩
  | left _ ih =>
    obtain ⟨a, ha, hl⟩ := ih hr hs
    rw [cells]
    exact lift_le hl (mem_union.mpr (Or.inl ha))
  | right _ ih =>
    obtain ⟨a, ha, hl⟩ := ih hr hs
    rw [cells]
    exact lift_le hl (mem_union.mpr (Or.inr ha))
  | @cat l r w v d e x y _ _ il ir =>
    obtain ⟨u, m, k, h₁, h₂, rfl⟩ := run_append_iff.mp hr
    obtain ⟨a, ha, hl⟩ := il h₁ hs
    have hu := h₁.closed hs
    obtain ⟨b, hb, hr⟩ := ir h₂ hu
    have hz : (u, m, d) ∈ splits D (m+k) (d+e) :=
      mem_product.mpr ⟨hu, mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right m k)),
        mem_box.mpr fun i => Nat.le_add_right (d i) (e i)⟩⟩
    rw [cells]
    suffices ∀ (S : Finset C), a + b ∈ S → ∃ z ∈ best S, z ≤ x + y by
      apply this
      refine mem_biUnion.mpr ⟨(u, m, d), hz, ?_⟩
      have he : (fun i => (d+e) i - d i) = e := by ext i; simp
      simp only [Nat.add_sub_cancel_left, he]
      exact mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha, hb⟩, rfl⟩
    intro S hS
    obtain ⟨z, hz, hle⟩ := best_le hS
    exact ⟨z, hz, hle.trans (add_le_add hl hr)⟩

/-- All attainable minima under a token cap and an arbitrary fixed vector of
nonnegative resource caps, including a per-length description price. -/
noncomputable def totals (D : Finset (List α)) (G : Expr α δ C)
    (K : ℕ) (cap : δ → ℕ) (price : ℕ → C) : Finset C :=
  (range (K+1)).biUnion fun n => (box cap).biUnion fun d =>
    (cells D G [] [] n d).image fun c => c + price n

/-- Feasibility and cost expressed without dynamic programming. -/
def feasible (D : Finset (List α)) (G : Expr α δ C) (K : ℕ)
    (cap : δ → ℕ) (price : ℕ → C) (v : C) : Prop :=
  ∃ w d n c, Emits G w d c ∧ Spell D w n ∧ n ≤ K ∧ (∀ i, d i ≤ cap i) ∧ v = c + price n

/-- A fallback plan guarantees that the minimum exists for any library. -/
noncomputable def taskCost (D : Finset (List α)) (G : Expr α δ C) (K : ℕ)
    (cap : δ → ℕ) (price : ℕ → C) (base : C) : C :=
  (insert base (totals D G K cap price)).min' (insert_nonempty ..)

/-- Exactness of grammar optimization for a fixed dictionary. -/
theorem taskCost_isLeast (D : Finset (List α)) (G : Expr α δ C) (K : ℕ)
    (cap : δ → ℕ) (price : ℕ → C) (base : C) :
    IsLeast {v | v = base ∨ feasible D G K cap price v} (taskCost D G K cap price base) := by
  let S := insert base (totals D G K cap price)
  have hm : taskCost D G K cap price base ∈ S := min'_mem ..
  have hle : ∀ v ∈ S, taskCost D G K cap price base ≤ v := fun v hv => min'_le _ _ hv
  constructor
  · rcases mem_insert.mp hm with he | hv
    · exact Or.inl he
    obtain ⟨n, hn, hv⟩ := mem_biUnion.mp hv
    obtain ⟨d, hd, hv⟩ := mem_biUnion.mp hv
    obtain ⟨c, hc, he⟩ := mem_image.mp hv
    obtain ⟨w, hw, hr⟩ := cells_sound hc
    exact Or.inr ⟨w, d, n, c, hw, run_iff_spell.mp hr, Nat.le_of_lt_succ (mem_range.mp hn),
      mem_box.mp hd, he.symm⟩
  · rintro v (rfl | ⟨w, d, n, c, hw, hs, hn, hd, rfl⟩)
    · exact hle _ (mem_insert_self ..)
    obtain ⟨a, ha, hl⟩ := cells_complete hw (run_iff_spell.mpr hs) (mem_insert_self ..)
    refine le_trans (hle (a + price n) ?_) (add_le_add_left hl _)
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨n, mem_range.mpr (Nat.lt_succ_of_le hn),
      mem_biUnion.mpr ⟨d, mem_box.mpr hd, mem_image.mpr ⟨a, ha, rfl⟩⟩⟩)

end MCCTheory.Grammar
