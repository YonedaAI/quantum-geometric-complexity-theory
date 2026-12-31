module

public import QGCT.Quantum.ProbeCompression
import Mathlib.Tactic.Linarith

/-!
# Reuse forced by disjoint query sets

Sum the irreducible merge count over many probes. Each live gate costs
one live input. Each irreducible merge costs a second one. Grouping by
source leaves only the excess fanout of a gate, weighted by the number
of probes where its value really varies. No bound on this weight is
assumed.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits

namespace QGCT.Quantum.IndexProbe

variable {n : ℕ} {J A : Type} {σ : Signature} (P : IndexProbe n J)
  (C : Circuit σ n 1) (I : Interpretation σ Bool)

open Classical in
def liveCost (w : Wire n C.size) : ℕ := if P.Live C I w then 1 else 0

lemma local_cost [Nonempty J] (g : Fin C.size) :
    P.liveCost C I (.gate g) + (if g ∈ P.merges C I then 1 else 0) ≤
      ∑ a, P.liveCost C I ((C.program.lines g).wires a) := by
  classical
  by_cases hg : g ∈ P.merges C I
  · obtain ⟨a,b,hab,ha,hb⟩ := P.merge_arguments C I hg
    apply le_trans _ (sum_le_sum_of_subset (s := {a,b}) (subset_univ _))
    simp [sum_pair hab,liveCost,hg,ha,hb,((P.mem_merges C I).mp hg).1]
  rw [ite_eq_right hg,add_zero]
  by_cases hw : P.Live C I (.gate g)
  · obtain ⟨a,ha⟩ := P.live_argument C I hw
    apply le_trans _ (single_le_sum (f := fun a => P.liveCost C I ((C.program.lines g).wires a))
      (fun _ _ => Nat.zero_le _) (mem_univ a))
    simp [liveCost,hw,ha]
  simp [liveCost,hw]

theorem sum_slots (v : Wire n C.size → ℕ) :
    (∑ i, C.outDeg (.input i) * v (.input i)) + (∑ g, C.outDeg (.gate g) * v (.gate g)) =
      ∑ g, ∑ a, v ((C.program.lines g).wires a) := by
  have he : (∑ w, C.outDeg w * v w) = ∑ p, v (C.slotWire p) := by
    rw [← sum_fiberwise univ C.slotWire (fun p => v (C.slotWire p))]
    refine sum_congr rfl fun w _ => ?_
    rw [C.outDeg_eq_card_filter]
    have h := sum_congr (s₁ := univ.filter (fun p => C.slotWire p = w)) rfl
      (f := fun p => v (C.slotWire p)) (g := fun _ => v w)
      (fun p hp => congrArg v (mem_filter.mp hp).2)
    rw [h,sum_const,smul_eq_mul]
  rw [← Equiv.sum_comp (Wire.equiv n C.size).symm,Fintype.sum_sum_type,
    Fintype.sum_sigma] at he
  exact he

theorem merge_le_reuse [Nonempty J] :
    (P.merges C I).card ≤ (∑ i, C.outDeg (.input i) * P.liveCost C I (.input i)) +
      ∑ g, (C.outDeg (.gate g) - 1) * P.liveCost C I (.gate g) := by
  have he := sum_le_sum (s := univ) (fun g _ => P.local_cost C I g)
  rw [sum_add_distrib,← card_filter,← sum_slots] at he
  have hc : (univ.filter fun g => g ∈ P.merges C I) = P.merges C I := by ext; simp
  rw [hc] at he
  have hf := sum_le_sum (s := univ) (fun g _ =>
    Nat.mul_le_mul_right (P.liveCost C I (.gate g)) (show C.outDeg (.gate g) ≤
      (C.outDeg (.gate g) - 1) + 1 by omega))
  simp only [add_mul,one_mul,sum_add_distrib] at hf
  omega

variable [Fintype A] (F : A → IndexProbe n J)

/-- Count only changes on actual probes, regardless of syntactic dependence. -/
def load (w : Wire n C.size) : ℕ := ∑ p, (F p).liveCost C I w

def multiplicity (g : Fin C.size) : ℕ :=
  (univ.filter fun p => g ∈ (F p).merges C I).card

def Disjoint : Prop := ∀ i p q, i ∈ (F p).block → i ∈ (F q).block → p = q

lemma load_le (w : Wire n C.size) : load C I F w ≤ Fintype.card A := by
  classical
  unfold load liveCost
  rw [← card_filter]
  exact card_le_univ _

lemma load_input (hd : Disjoint F) (i : Fin n) : load C I F (.input i) ≤ 1 := by
  classical
  unfold load liveCost
  rw [← card_filter,card_le_one]
  intro p hp q hq
  exact hd i p q ((F p).live_input C I (mem_filter.mp hp).2)
    ((F q).live_input C I (mem_filter.mp hq).2)

theorem total_merges :
    ∑ p, ((F p).merges C I).card = ∑ g, multiplicity C I F g := by
  unfold multiplicity
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← card_filter]
  congr 1
  ext
  simp

/-- The entire excess over direct input reads is paid for by reuse of
gate outputs, weighted by the number of probes on which they vary. -/
theorem reuse_bound [Nonempty J] (hd : Disjoint F) :
    (∑ g, multiplicity C I F g) ≤ (∑ i, C.outDeg (.input i)) +
      ∑ g, (C.outDeg (.gate g) - 1) * load C I F (.gate g) := by
  rw [← total_merges]
  apply le_trans (sum_le_sum fun p _ => (F p).merge_le_reuse C I)
  rw [sum_add_distrib,sum_comm, sum_comm (s := univ) (t := univ (α := Fin C.size))]
  simp only [← mul_sum]
  exact Nat.add_le_add_right (sum_le_sum fun i _ =>
    (Nat.mul_le_mul_left _ (load_input C I F hd i)).trans_eq (Nat.mul_one _)) _

theorem aggregate [Fintype J] [Nonempty J] {f : BooleanFunction n}
    (hc : C.Computes I (single f)) (hp : ∀ p, (F p).Reads f)
    (hr : ∀ g, σ.Arity (C.program.lines g).op ≤ 2) :
    Fintype.card A * Fintype.card J ≤ 4 * (∑ g, multiplicity C I F g) +
      2 * Fintype.card A := by
  have h := sum_le_sum (s := univ) (fun p _ => (F p).merge_bound C I hc (hp p) hr)
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,← mul_sum,total_merges,sum_const,
    card_univ,smul_eq_mul,Nat.mul_comm _ 2] at h
  exact h

/-- Distinct gates irreducible for more than r probes. -/
def wideMerges (r : ℕ) : Finset (Fin C.size) :=
  univ.filter fun g => r < multiplicity C I F g

/-- Repeated argument slots supplied by gates live for more than r probes. -/
def wideReuse (r : ℕ) : ℕ :=
  ∑ g ∈ univ.filter (fun g => r < load C I F (.gate g)), (C.outDeg (.gate g) - 1)

theorem slots_bound (hr : ∀ g, σ.Arity (C.program.lines g).op ≤ 2) :
    (∑ i, C.outDeg (.input i)) + (∑ g, C.outDeg (.gate g)) ≤ 2 * C.size := by
  have h := sum_slots C (fun _ => 1)
  simp only [mul_one,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  rw [h]
  simpa [mul_comm] using sum_le_sum (s := univ) (fun g _ => hr g)

theorem wide_merges_bound (r : ℕ) : (∑ g, multiplicity C I F g) ≤
    C.size * r + Fintype.card A * (wideMerges C I F r).card := by
  unfold wideMerges
  rw [card_filter,mul_sum]
  have hs : C.size * r = ∑ _ : Fin C.size, r := by simp
  rw [hs,← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  split
  · have h : multiplicity C I F g ≤ Fintype.card A := card_le_univ _
    omega
  · omega

theorem wide_reuse_bound [Nonempty J] (hd : Disjoint F)
    (hr : ∀ g, σ.Arity (C.program.lines g).op ≤ 2) {r : ℕ} (hr' : 1 ≤ r) :
    (∑ g, multiplicity C I F g) ≤ 2 * C.size * r + Fintype.card A * wideReuse C I F r := by
  have h₁ := Nat.mul_le_mul_right r (slots_bound C hr)
  rw [add_mul] at h₁
  have h₂ : (∑ g, (C.outDeg (.gate g)-1) * load C I F (.gate g)) ≤
      (∑ g, C.outDeg (.gate g)) * r + Fintype.card A * wideReuse C I F r := by
    unfold wideReuse
    rw [sum_filter,sum_mul,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    split
    · apply le_add_left
      rw [Nat.mul_comm (Fintype.card _)]
      exact Nat.mul_le_mul_left _ (load_le C I F _)
    · apply le_add_right
      exact Nat.mul_le_mul (Nat.sub_le _ _) (not_lt.mp (by assumption))
  have h₃ := Nat.mul_le_mul_left (∑ i, C.outDeg (.input i)) hr'
  have h := reuse_bound C I F hd
  omega

end QGCT.Quantum.IndexProbe
