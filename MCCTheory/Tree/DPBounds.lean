module

public import MCCTheory.Tree.DP

/-!
Counts of occupied cells and candidate pairs in a bottom-up evaluation that
tabulates each branch and parent label once. These counts do not measure
the running time of evaluating a recursive Lean definition without sharing.
-/

@[expose] public section
namespace MCCTheory.Tree.DP.Model
open Finset

variable {V W : Type*} [AddCommMonoid W] {M : Model V W}
variable {t u : Branch V} {p : Option ℕ} {x : Entry W} {f : V → Offer W}

theorem Run.bounds (hx : M.Run f t p x) :
    M.fits x.1 ∧ close p x.1.label ∧ x.1.label = (f t.top).label := by
  induction t generalizing p x with
  | one v =>
    rw [Run] at hx
    obtain ⟨⟨_, hc, hfit⟩, rfl⟩ := hx
    exact ⟨hfit, hc, rfl⟩
  | graft t u ih _ =>
    rw [Run] at hx
    obtain ⟨l, r, hl, _, ⟨_, hfit⟩, rfl⟩ := hx
    exact ⟨hfit, (ih hl).2⟩

private def compatible : Option ℕ → Finset ℕ
  | none => {0}
  | some n => {n - 1, n, n + 1}

private theorem mem_compatible {n : ℕ} (hc : close p n) : n ∈ compatible p := by
  cases p <;> simp [compatible, close] at * <;> omega

private theorem card_compatible (p : Option ℕ) : (compatible p).card ≤ 3 := by
  cases p with
  | none => simp [compatible]
  | some n =>
    have h := card_insert_le (n - 1) {n, n + 1}
    have h' := card_insert_le n {n + 1}
    rw [card_singleton] at h'
    rw [compatible]
    omega

private def encode (k : Key) := (k.label, k.count, k.credits, k.ready)

private theorem encode_injective : Function.Injective encode := by
  rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
  simpa [encode] using h

variable [DecidableEq V] [LinearOrder W]

/-- A fixed parent label allows three child labels and two flag values. -/
theorem table_card (M : Model V W) (ht : t.Simple) (p : Option ℕ) :
    (M.table t p).card ≤ 6 * (M.s + 1) * (M.D + 1) := by
  let keys := compatible p ×ˢ range (M.s + 1) ×ˢ range (M.D + 1) ×ˢ (univ : Finset Bool)
  have h : (M.table t p).card ≤ keys.card := by
    apply card_le_card_of_injOn (fun z => encode z.1)
    · intro z hz
      obtain ⟨g, hg⟩ := table_sound ht hz
      obtain ⟨⟨_, hk, he⟩, hc, _⟩ := hg.bounds
      exact mem_product.mpr ⟨mem_compatible hc, mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le hk), mem_product.mpr
          ⟨mem_range.mpr (Nat.lt_succ_of_le he), mem_univ _⟩⟩⟩
    · exact fun _ h₁ _ h₂ heq => table_unique h₁ h₂ (encode_injective heq)
  apply h.trans
  simp only [keys, card_product, card_range, card_univ, Fintype.card_bool]
  exact (Nat.mul_le_mul_right _ (card_compatible p)).trans (by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    exact le_rfl)

/-- Number of pairs tested at one graft, before the budget and readiness tests. -/
def pairs (M : Model V W) (t u : Branch V) (p : Option ℕ) :=
  ∑ l ∈ M.table t p, (M.table u (some l.1.label)).card

theorem pairs_le (M : Model V W) (ht : t.Simple) (hu : u.Simple) (p : Option ℕ) :
    M.pairs t u p ≤ (6 * (M.s + 1) * (M.D + 1)) ^ 2 := by
  let B := 6 * (M.s + 1) * (M.D + 1)
  calc
    _ ≤ ∑ _l ∈ M.table t p, B := Finset.sum_le_sum fun _ _ => M.table_card hu _
    _ = (M.table t p).card * B := by simp
    _ ≤ B ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right B (M.table_card ht p)

/-- Total number of candidate pairs when every child fold is processed
once per possible parent label, including a sentinel for the root. -/
def pairCount (M : Model V W) : Branch V → ℕ
  | .one _ => 0
  | .graft t u => pairCount M t + pairCount M u + M.pairs t u none +
      ∑ i ∈ range (M.H + 1), M.pairs t u (some i)

theorem pairCount_le (M : Model V W) (ht : t.Simple) :
    M.pairCount t ≤ (t.nodes.card - 1) *
      ((M.H + 2) * (6 * (M.s + 1) * (M.D + 1)) ^ 2) := by
  let B := (6 * (M.s + 1) * (M.D + 1)) ^ 2
  induction t with
  | one v => simp [pairCount]
  | graft t u ih₁ ih₂ =>
    obtain ⟨ht, hu, hd⟩ := ht
    have hs : (∑ i ∈ range (M.H + 1), M.pairs t u (some i)) ≤ (M.H + 1) * B := by
      simpa using Finset.sum_le_sum (s := range (M.H + 1))
        (f := fun i => M.pairs t u (some i)) (g := fun _ => B)
        (fun _ _ => M.pairs_le ht hu _)
    have hcnt : (t.nodes ∪ u.nodes).card - 1 = t.nodes.card - 1 + (u.nodes.card - 1) + 1 := by
      rw [card_union_of_disjoint hd]
      have := card_pos.mpr (show t.nodes.Nonempty from ⟨_, t.top_mem⟩)
      have := card_pos.mpr (show u.nodes.Nonempty from ⟨_, u.top_mem⟩)
      omega
    rw [pairCount, Branch.nodes, hcnt, Nat.add_mul, Nat.add_mul, one_mul]
    have hlast : M.pairs t u none + (∑ i ∈ range (M.H + 1), M.pairs t u (some i))
        ≤ (M.H + 2) * B := by
      rw [show M.H + 2 = 1 + (M.H + 1) by omega, Nat.add_mul, one_mul]
      exact Nat.add_le_add (M.pairs_le ht hu none) hs
    rw [Nat.add_assoc]
    exact Nat.add_le_add (Nat.add_le_add (ih₁ ht) (ih₂ hu)) hlast

end MCCTheory.Tree.DP.Model
