module

public import QGCT.Quantum.TokenMetric
public import Mathlib.Data.Nat.Dist

/-!
# Coordinate wire length without a scheduling assumption

A source wire spans the interval containing its location and all of
its readers. Count that interval only once. Slicing at all integer
thresholds measures these spans and also bounds their sum by the
ordinary argument lengths. Gates need not appear in topological order.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits QGCT.BooleanSemantics

namespace QGCT.Quantum.Placement

variable {n m : ℕ} {σ : Signature} (C : Circuit σ n 1)
    (z : Wire n C.size → ℕ)

def side (t : ℕ) (u : Wire n C.size) := decide (z u < t)

def levelCount := (univ : Finset (Wire n C.size)).sup z + 1

def span (u : Wire n C.size) :=
  ((range (levelCount C z)).filter fun t => u ∈ crossing C (side C z t)).card

def lineCost := ∑ u, span C z u

lemma distance_levels (u v : Wire n C.size) :
    (∑ t ∈ range (levelCount C z), if side C z t u ≠ side C z t v then 1 else 0) =
      Nat.dist (z u) (z v) := by
  have hu : z u < levelCount C z := Nat.lt_succ_of_le (le_sup (f := z) (mem_univ u))
  have hv : z v < levelCount C z := Nat.lt_succ_of_le (le_sup (f := z) (mem_univ v))
  have he : ((range (levelCount C z)).filter fun t => side C z t u ≠ side C z t v) =
      Ioc (min (z u) (z v)) (max (z u) (z v)) := by
    ext t
    simp only [mem_filter,mem_range,mem_Ioc,side,ne_eq,decide_eq_decide]
    omega
  rw [← card_filter,he,Nat.card_Ioc]
  unfold Nat.dist
  omega

lemma line_levels :
    lineCost C z = ∑ t ∈ range (levelCount C z), (crossing C (side C z t)).card := by
  simp only [lineCost,span,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← card_filter]
  exact congrArg Finset.card (by ext; simp)

theorem line_le_arguments :
    lineCost C z ≤ ∑ p : C.Slot, Nat.dist (z (C.slotWire p)) (z (.gate p.1)) := by
  rw [line_levels]
  simp_rw [← distance_levels C z]
  rw [sum_comm (γ := C.Slot)]
  apply sum_le_sum
  intro t _
  rw [← card_filter]
  exact card_image_le

theorem span_ge (u : Wire n C.size) (p : C.Slot) (hp : C.slotWire p = u) :
    Nat.dist (z u) (z (.gate p.1)) ≤ span C z u := by
  rw [← distance_levels C z,← card_filter]
  apply card_le_card
  intro t ht
  exact mem_filter.mpr ⟨(mem_filter.mp ht).1,mem_image.mpr ⟨p,
    mem_filter.mpr ⟨mem_univ _,hp.symm ▸ (mem_filter.mp ht).2⟩,hp⟩⟩

variable {G : Circuit σ (m*m) 1} {I : Interpretation σ Bool}

theorem line (x : Wire (m*m) G.size → ℕ) (hm : 32 ≤ m)
    (hc : G.Computes I (single (directedHamiltonian m))) :
    (∑ i ∈ arcInputs m, ∑ j ∈ arcInputs m, Nat.dist (x (.input i)) (x (.input j))) ≤
      62*(arcInputs m).card*lineCost G x := by
  rw [line_levels,mul_sum]
  simp_rw [← distance_levels G x]
  have h := sum_le_sum (s := range (levelCount G x))
    (fun t _ => pair_cut (side G x t) hm hc)
  rw [sum_comm] at h
  simpa only [sum_comm (s := range (levelCount G x)) (t := arcInputs m)] using h

end QGCT.Quantum.Placement
