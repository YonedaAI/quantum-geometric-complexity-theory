module

public import QGCT.Batch.Spread

/-!
# Producer counts and simultaneous choices of contexts

A fixed operand set for a function may fail on a fraction of the actual
producer occurrences. Dropping those failures from all producer classes
at once costs at most the same fraction of the total gate count.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

variable {n a b N c : ℕ} {R Q : Rules (Pool n)} {x y : BooleanFunction n}
  {A B : Multiset (Pool n)} {S T : Pool n}
  {m : Move (Pool n)} {M : Multiset (Move (Pool n))}

/-- The move adds the new function `x` to precisely the pool `S`. -/
def ProducesAt (x : BooleanFunction n) (S : Pool n) (m : Move (Pool n)) : Prop :=
  x ∉ S ∧ m = ⟨{S}, {insert x S}, 1⟩

theorem ProducesAt.unique (h : ProducesAt x S m) (h' : ProducesAt y T m) : x = y ∧ S = T := by
  have he := h.2.symm.trans h'.2
  simp only [Move.mk.injEq, Multiset.singleton_inj] at he
  obtain ⟨rfl, he, _⟩ := he
  have hx : x ∈ insert y S := he ▸ Set.mem_insert _ _
  exact ⟨(Set.mem_insert_iff.mp hx).resolve_right h.1, rfl⟩

theorem ProducesAt.adds (h : ProducesAt x S m) (hm : m ∈ R) : Adds R x S :=
  ⟨h.1, h.2 ▸ hm⟩

/-- All productive occurrences of one label in a given trace. -/
def productions (M : Multiset (Move (Pool n))) (x : BooleanFunction n) : ℕ :=
  M.countP (fun m => ∃ S, ProducesAt x S m)

/-- Productive occurrences where a proposed operand set is unavailable. -/
def failures (M : Multiset (Move (Pool n))) (x : BooleanFunction n) (T : Pool n) : ℕ :=
  M.countP (fun m => ∃ S, ProducesAt x S m ∧ ¬ T ⊆ S)

theorem failures_empty (M : Multiset (Move (Pool n))) (x : BooleanFunction n) :
    failures M x ∅ = 0 := by
  simp [failures]

theorem Traced.failures_common (u : Traced R A B c M) (x : BooleanFunction n) :
    failures M x (common R x) = 0 := by
  refine Multiset.countP_eq_zero.mpr ?_
  rintro m hm ⟨S, hs, hn⟩
  exact hn (hs.adds (u.allowed _ hm)).common_subset

theorem producer_sum (m : Move (Pool n)) :
    (∑ x : BooleanFunction n, if ∃ S, ProducesAt x S m then 1 else 0) ≤ m.cost := by
  by_cases h : ∃ x S, ProducesAt x S m
  · obtain ⟨x, S, hs⟩ := h
    rw [sum_eq_single x]
    · have hc : m.cost = 1 := hs.2.symm ▸ rfl
      rw [hc, ite_eq_left (show ∃ S, ProducesAt x S m from ⟨S, hs⟩)]
    · intro y _ hy
      apply ite_eq_right
      rintro ⟨T, ht⟩
      exact hy (ht.unique hs).1
    · simp
  · push Not at h
    simp [h]

theorem Traced.production_budget (u : Traced R A B c M) :
    (∑ x, productions M x) ≤ c := by
  induction u with
  | refl => simp [productions]
  | cons m hm Z _ ih =>
    unfold productions at ih ⊢
    simp only [Multiset.countP_cons, sum_add_distrib]
    exact (Nat.add_le_add ih (producer_sum m)).trans (Nat.add_comm _ _).le

/-- Retain all moves except productive occurrences missing the selected
operand set for their own label. -/
def retain (R : Rules (Pool n)) (D : BooleanFunction n → Pool n) : Rules (Pool n) :=
  R.filter fun m => ∀ x S, ProducesAt x S m → D x ⊆ S

theorem retain_subset (R : Rules (Pool n)) (D : BooleanFunction n → Pool n) : retain R D ⊆ R :=
  filter_subset _ _

theorem retain_common (R : Rules (Pool n)) (D : BooleanFunction n → Pool n)
    (x : BooleanFunction n) : D x ⊆ common (retain R D) x :=
  fun _ hy S hs => (mem_filter.mp hs.2).2 x S ⟨hs.1, rfl⟩ hy

theorem Traced.omitted_le (u : Traced R A B c M) (D : BooleanFunction n → Pool n) :
    omitted (retain R D) M ≤ ∑ x, failures M x (D x) := by
  induction u with
  | refl => simp [omitted, failures]
  | cons m hm Z _ ih =>
    unfold failures omitted at ih ⊢
    simp only [Multiset.countP_cons, sum_add_distrib]
    refine Nat.add_le_add ih ?_
    split
    · next h =>
      have hn := h.1
      simp only [retain, mem_filter, hm, true_and] at hn
      push Not at hn
      obtain ⟨x, S, hs, he⟩ := hn
      apply le_trans _ (single_le_sum (f := fun y =>
        if ∃ T, ProducesAt y T m ∧ ¬ D y ⊆ T then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ x))
      rw [ite_eq_left (show ∃ T, ProducesAt x T m ∧ ¬ D x ⊆ T from ⟨S, hs, he⟩)]
    · exact Nat.zero_le _

/-- Per-label budgets add without any dependence on the number of
different functions or producer contexts. -/
theorem Traced.retain_bound (u : Traced R A B c M) (D : BooleanFunction n → Pool n)
    (h : ∀ x, b * failures M x (D x) ≤ a * productions M x) :
    b * omitted (retain R D) M ≤ a * c := by
  apply (Nat.mul_le_mul_left b (u.omitted_le D)).trans
  apply le_trans _ (Nat.mul_le_mul_left a u.production_budget)
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun x _ => h x

end QGCT.Batch
