module

public import Mathlib.Order.Bounds.Defs
public import Mathlib.Algebra.Group.Basic

/-!
The introductory example, with rows in ascending order. The three fixed streams are
interpreted on arbitrary inputs and their token and gate costs are compared.
-/

@[expose] public section
namespace MCCTheory.Reuse.Intro

inductive Op where
  | add (j : Nat) | sub (j : Nat) | save | read | write (j : Nat)
  deriving DecidableEq

open Op

def taskA : List Op :=
  [add 1, add 2, add 3, save, read, sub 3, write 2, read, write 3, read, add 4, write 4]

def shortB : List Op := [add 1, add 2, save, read, write 2, read, add 3, write 3]

def longB : List Op := [add 1, add 2, add 3, save, read, sub 3, write 2, read, write 3]

variable {V : Type*} [AddGroup V]

/-- A single accumulator, an export and the remaining ordered output writes.
The export starts at zero. Every read in the examples follows a save. -/
def writes (x : Nat → V) (a e : V) : List Op → List (Nat × V)
  | [] => []
  | .add j :: rest => writes x (a + x j) e rest
  | .sub j :: rest => writes x (a - x j) e rest
  | .save :: rest => writes x a a rest
  | .read :: rest => writes x e e rest
  | .write j :: rest => (j, a) :: writes x a e rest

/-- Both B plans deliver the same requested prefix sums, even when A and B
are run on different inputs. -/
theorem prefix_outputs (x : Nat → V) :
    let s₂ := x 0 + x 1 + x 2
    let s₃ := s₂ + x 3
    let expected := [(2, s₂), (3, s₃)]
    writes x (x 0) 0 taskA = expected ++ [(4, s₃ + x 4)] ∧
      writes x (x 0) 0 shortB = expected ∧ writes x (x 0) 0 longB = expected := by
  simp [taskA, shortB, longB, writes]

def gates (s : List Op) : Nat :=
  s.countP fun t => match t with
    | add _ | sub _ => true
    | _ => false

def base (b : List Op) : Nat := gates taskA + gates b + taskA.length + b.length

def UniquePairs (s : List Op) : Prop :=
  ∀ i j : Fin s.length, (s.drop i.val).take 2 = (s.drop j.val).take 2 → i = j

/-- Each stream has distinct adjacent pairs. Hence no word of length at least
two can be called twice on the same stream. -/
theorem trace_check :
    base shortB = 28 ∧ base longB = 30 ∧
    UniquePairs taskA ∧ UniquePairs shortB ∧ UniquePairs longB := by
  unfold UniquePairs
  decide

/-- Either there is no definition or one literal word is used on both streams.
A definition used just once costs one more than spelling its expansion. -/
def costs (b : List Op) : Set Nat :=
  {n | n = base b ∨ ∃ w : List Op, 2 ≤ w.length ∧ w <:+: taskA ∧ w <:+: b ∧
    n = gates taskA + gates b + (taskA.length - w.length) + (b.length - w.length)
        + w.length + 2}

private theorem short_bound {w : List Op} (ha : w <:+: taskA) (hb : w <:+: shortB) :
    w.length ≤ 2 := by
  have check : ∀ i : Fin taskA.length, ¬ (taskA.drop i.val).take 3 <:+: shortB := by
    decide
  apply Nat.le_of_not_lt
  intro h3
  obtain ⟨u, v, huv⟩ := ha
  have hu : u.length < taskA.length := by
    rw [← huv, List.length_append, List.length_append]
    omega
  apply check ⟨u.length, hu⟩
  change (taskA.drop u.length).take 3 <:+: shortB
  rw [← huv, List.append_assoc, List.drop_left, List.take_append_of_le_length h3]
  exact (List.take_prefix 3 w).isInfix.trans hb

/-- Freezing the shorter plan costs 28 even after choosing a name. Using the
entire longer B stream as a name attains 23, including its nine-token fee. -/
theorem optimal_costs : IsLeast (costs shortB) 28 ∧ IsLeast (costs longB) 23 := by
  constructor
  · refine ⟨Or.inl rfl, ?_⟩
    rintro n (rfl | ⟨w, hw, ha, hb, rfl⟩)
    · decide
    · have he := Nat.le_antisymm (short_bound ha hb) hw
      rw [he]
      decide
  · refine ⟨Or.inr ⟨longB, by decide, by decide, by decide, rfl⟩, ?_⟩
    rintro n (rfl | ⟨w, _, _, hb, rfl⟩)
    · decide
    · have h : w.length ≤ 9 := hb.length_le
      change 23 ≤ 9 + (12 - w.length) + (9 - w.length) + w.length + 2
      omega

end MCCTheory.Reuse.Intro
