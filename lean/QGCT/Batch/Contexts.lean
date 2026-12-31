module

public import QGCT.Batch.Templates

/-!
# A simulation bound from common producer contexts

The common context of an internal function is the intersection of all
source pools in which the function is newly added by a paid move. A
computation from this context can be reused in place of every producer.
A bound of `d` gates on these computations implies a factor-`d` bound on
all batch savings. The final target is exempt from the common-context
condition.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {n d N c : ℕ} {R : Rules (Pool n)} {t x : BooleanFunction n} {S : Pool n}

def Adds (R : Rules (Pool n)) (x : BooleanFunction n) (S : Pool n) : Prop :=
  x ∉ S ∧ (⟨{S}, {insert x S}, 1⟩ : Move (Pool n)) ∈ R

def common (R : Rules (Pool n)) (x : BooleanFunction n) : Pool n :=
  {y | ∀ S, Adds R x S → y ∈ S}

def Resolvable (R : Rules (Pool n)) (t : BooleanFunction n) (d : ℕ) : Prop :=
  ∀ x, x ≠ t → CheapFrom (common R x) x d

theorem Adds.common_subset (h : Adds R x S) : common R x ⊆ S := fun _ hy => hy S h

theorem Adds.gate_witness (h : Adds R x S) (hr : R ⊆ rules n) :
    ∃ (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n),
      (∀ i, v i ∈ S) ∧ applyGate o v = x := by
  have hm := (mem_rules _).mp (hr h.2)
  rcases hm with he | ⟨A, B, _, he⟩ | ⟨A, B, he⟩ | ⟨A, o, v, hv, he⟩
  · simp [seed] at he
  · simp [discard] at he
  · simp [exchange] at he
  · simp [gate] at he
    obtain ⟨rfl, ht⟩ := he
    refine ⟨o, v, hv, ?_⟩
    have hu : x ∈ insert (applyGate o v) A := ht.symm ▸ Set.mem_insert _ _
    exact ((Set.mem_insert_iff.mp hu).resolve_right h.1).symm

theorem Adds.cheap (h : Adds R x S) (hr : R ⊆ rules n) : CheapFrom S x 1 := by
  obtain ⟨o, v, hv, he⟩ := h.gate_witness hr
  refine ⟨{x}, (Set.ncard_singleton _).le, ?_⟩
  rw [← he]
  exact Derives.gate o v rfl (fun i => Derives.given (hv i))

theorem Resolvable.template (h : Resolvable R t d) :
    ∃ H : Template t d, ∀ y U, Adds R y U → H.deps y ⊆ U := by
  let D := fun x => if x ∈ inputs n then ∅ else common R x
  have ht (x : BooleanFunction n) : ∃ W : Pool n,
      (x ∈ inputs n → W = ∅) ∧ W.ncard ≤ d ∧ (x ≠ t → Derives (D x) W x) := by
    by_cases hx : x ∈ inputs n
    · exact ⟨∅, fun _ => rfl, by simp, fun _ => Derives.input hx⟩
    by_cases he : x = t
    · exact ⟨∅, fun _ => rfl, by simp, fun h => False.elim (h he)⟩
    obtain ⟨W, hw, hu⟩ := h x he
    exact ⟨W, fun h => False.elim (hx h), hw, fun _ => by simpa only [D, ite_eq_right hx] using hu⟩
  choose W hw hu hv using ht
  let H : Template t d :=
    ⟨D, W, fun x hx => ⟨by simp [D, hx], hw x hx⟩, hv, fun x _ => hu x⟩
  refine ⟨H, fun y U hy => ?_⟩
  change D y ⊆ U
  unfold D
  split
  · exact Set.empty_subset _
  exact hy.common_subset

namespace Template

variable (H : Template t d)

def load (A : Multiset (Pool n)) := (A.map H.value).sum

theorem load_add (A B : Multiset (Pool n)) :
    H.load (A + B) = H.load A + H.load B := by simp [load]

theorem move_bound (hd : 1 ≤ d) (hr : R ⊆ rules n)
    (h : ∀ y U, Adds R y U → H.deps y ⊆ U) (m : Move (Pool n)) (hm : m ∈ R) :
    H.load m.give ≤ H.load m.take + d * m.cost := by
  rcases (mem_rules _).mp (hr hm) with
    rfl | ⟨A, B, ht, rfl⟩ | ⟨A, B, rfl⟩ | ⟨A, o, v, hv, rfl⟩
  · simp [load, seed, H.value_free]
  · simpa [load, discard] using H.value_mono ht
  · simpa [exchange, load, Multiset.map_add, Multiset.sum_add] using H.value_square A B
  · simp only [gate, load, Multiset.map_singleton, Multiset.sum_singleton, Nat.mul_one]
    by_cases ha : applyGate o v ∈ A
    · rw [Set.insert_eq_of_mem ha]
      omega
    by_cases he : applyGate o v = t
    · rw [he]
      exact (H.value_output o v hv he).trans (Nat.add_le_add_left hd _)
    exact H.value_internal he (h _ _ ⟨ha, hm⟩)

theorem run_bound (hd : 1 ≤ d) (hr : R ⊆ rules n)
    (h : ∀ y U, Adds R y U → H.deps y ⊆ U)
    {A B : Multiset (Pool n)} (u : Run R A B c) : H.load B ≤ H.load A + d*c := by
  induction u with
  | refl => simp
  | cons m hm Z _ ih =>
    rw [load_add] at ih
    rw [load_add, Nat.mul_add]
    have he := H.move_bound hd hr h m hm
    omega

end Template

/-- One reusable computation per internal function suffices to simulate
the batch within its worst common-context cost. No upper bound on the
number of exchange steps or on the number of pools is required. -/
theorem Resolvable.simulate (h : Resolvable R t d) (hd : 1 ≤ d) (hr : R ⊆ rules n)
    (u : Run R (N • {∅}) (N • {{t}}) c) :
    N * complexity interpretation (single t) ≤ d * c := by
  obtain ⟨H, ht⟩ := h.template
  have he := H.run_bound hd hr ht u
  have hz : H.value ∅ = 0 :=
    Nat.eq_zero_of_le_zero ((H.value_mono (Set.empty_subset _)).trans H.value_free.le)
  simp only [Template.load, Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton,
    Multiset.sum_singleton, nsmul_eq_mul, Nat.cast_id, hz, H.value_target, mul_zero, zero_add] at he
  rw [← singleton_cost_one, batchCost_one]
  exact he

theorem expensive_internal (hd : 1 ≤ d) (hr : R ⊆ rules n)
    (u : Run R (N • {∅}) (N • {{t}}) c)
    (hs : d * c < N * complexity interpretation (single t)) :
    ∃ x, x ≠ t ∧ ¬ CheapFrom (common R x) x d := by
  by_contra! hf
  exact hs.not_ge (Resolvable.simulate hf hd hr u)

end QGCT.Batch
