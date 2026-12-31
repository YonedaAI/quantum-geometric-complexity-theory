module

public import QGCT.Quantum.BasinCover

/-!
# Six units per gate and twenty-three per selected label

The surcharge for small saturated blocks is at most three per block.
The doubled charges below account for omitted labels using the same
mark classification as in the three-leaf case.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Basin

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))

open QGCT.Quantum.Pivotal (raw_gates cap)

variable (v : ↥(omitted A) → Wire (m*m) C.size)
  (he : ∀ i, Tags A i.val (v i)) (hi : Function.Injective v)

open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

open QGCT.Quantum.Tripod (stubs)

include f hm hc in
theorem price (ht : 2*(k+1)^t+2 < m) :
    23*(selected A).card+7*((refund A).card+(duplicate A).card)+5*(premium A).card+
      6*(spent A).card+12*(crowded A).card+6*(paid A).card+(spare A k t).card ≤
    6*C.size+6*((billable A k t).card+(extra A).card+(leftovers A).card+
      (large C k).card+(transition A k t).card+1)+3*(terminals A k t).card := by
  have hd : 2*(selected A).card ≤ (directSet A).card := (independent f).count
  have hh : (available A).card+(crowded A).card = (Reclaim.room A).card :=
    card_sdiff_add_card_eq_card (Pivotal.crowded_room f hm hc)
  have := wet_total A k t
  have := dry_count f hm hc
  have := Pivotal.bonuses f hm hc
  have := reserved_count A
  have := Reclaim.partition f
  have := remainder_sum A k t (directSet A)
  have := remainder_sum A k t (reserved A)
  have he := terminal_cost f k t
  unfold Tripod.inner at he
  have := wet_outer A k t
  have := spare_count f hm hc ht
  have := premium_count f hc ht hm
  omega


def charge (A : Finset (Gain C (arcInputs m))) (i : Fin (m*m)) :=
  if i ∈ duplicate A then 8 else if i ∈ premium A then 22 else
    if i ∈ refund A then 32 else if i ∈ scarce A then 46 else 23

lemma charge_max : charge A i ≤ 46 := by unfold charge;split_ifs <;> decide

lemma charge_normal (hs : i ∉ scarce A) : charge A i ≤ 32 := by
  simp only [charge,ite_eq_right hs]
  split_ifs <;> decide


lemma costly (h : 22 < charge A i) : 14 < Tripod.charge A i := by
  unfold charge at h
  unfold Tripod.charge
  split_ifs at * <;> omega

lemma elevated (h : 20 < charge A i) : 12 < Tripod.charge A i := by
  unfold charge at h
  unfold Tripod.charge
  split_ifs at * <;> omega

include f hm hc

lemma charge_gate (hi : i ∈ omitted A) (he : Tags A i (.gate g)) : charge A i ≤ 22 :=
  le_of_not_gt fun h => (costly h).not_ge (Tripod.charge_gate f hm hc hi he)

lemma after_scarce (a : Lone A i g) (hj : j ∈ omitted A) (ne : j ≠ i)
    (he : Tags A j w) (hp : w ∈ parents C (.gate g)) :
    charge A j ≤ 8+15*(if g ∈ crowded A then 1 else 0) := by
  have h := Tripod.after_scarce f hm hc a hj ne he hp
  unfold charge
  unfold Tripod.charge at h
  split_ifs at * <;> omega

lemma charge_pays (hi : i ∈ omitted A) (hw : w ∈ Frontier.layer A 1) (he : Tags A i w) :
    46 ≤ (incidences A w).card * charge A i +
      14*(if i ∈ refund A then 1 else 0)+14*(if i ∈ duplicate A then 1 else 0)+
      10*(if i ∈ premium A then 1 else 0) := by
  have ho := occurs hw
  by_cases hd : i ∈ duplicate A
  · have hr := Pivotal.duplicate_refund f hd
    have hp : i ∈ premium A :=
      mem_premium.mpr ⟨hr,.inl (Pivotal.mem_duplicate.mp hd).2.1⟩
    simp only [charge,ite_eq_left hd,ite_eq_left hr,ite_eq_left hp]
    omega
  by_cases hr : i ∈ refund A
  · simp only [charge,ite_eq_right hd,ite_eq_left hr]
    split <;> omega
  have hp : i ∉ premium A := fun h => hr (mem_premium.mp h).1
  simp only [charge,ite_eq_right hd,ite_eq_right hr,ite_eq_right hp]
  split
  · omega
  next hs =>
    have hne : (incidences A w).card ≠ 1 := by
      intro h
      rw [raw hm hc f hi he hr] at h
      exact hs (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,hr⟩,h⟩)
    omega



end QGCT.Quantum.Basin
