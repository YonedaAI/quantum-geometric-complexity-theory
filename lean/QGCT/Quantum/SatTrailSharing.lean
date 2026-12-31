module

public import QGCT.Quantum.SatTrailGate

/-!
# A capped price for all reused gates left unresolved
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrail

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {P : Finset (Pins C)}
    {A B U : Finset (BitString n)} {K : Type}

variable {J : Type} {σ : BitString n → J} {t q b s r : ℕ}

open SatConditional

variable {x y : BitString n} {u : Pins C}
    {F T₁ T₂ : BitString n → Finset (Pins C)}

/-- The cap is paid only on excess uses. Each price is the smaller
of the threshold and the minimum formula size of the actual signal on
the initial cell. -/
def cap (C : Circuit signature L 1) (e : BitString n → BitString L)
    (A : Finset (BitString n)) (t : ℕ) :=
  reads C e + ∑ g, (uses C (.gate g) - 1) * min t (least C e (.gate g) A)

def saved (C : Circuit signature L 1) (P : Finset (Pins C)) :=
  ∑ w ∈ P, (uses C w - 1)

theorem exchange (hp : Projection e) (hi : ∀ i, Wire.input i ∉ P)
    (A : Finset (BitString n)) (x : BitString n) :
    spent C e A P x ≤ reads C e +
      ∑ g, (uses C (.gate g) - 1) * residualSize C e A P x (.gate g) := by
  let b := residualSize C e A P x
  let m := localSize C e A P x
  have he : (∑ g, m (.gate g)) + b (C.outputs 0) ≤
      (∑ i, uses C (.input i) * b (.input i)) + (∑ g, uses C (.gate g) * b (.gate g)) := by
    rw [sum_uses]
    exact Nat.add_le_add_right (sum_le_sum fun _ _ => gate_le hp A P x _) _
  have hu : (∑ w ∈ P, m w) + ∑ g, b (.gate g) = ∑ g, m (.gate g) := by
    rw [selected_cost hi,← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    by_cases h : Wire.gate g ∈ P <;> simp [b,m,residualSize,h]
  have hi' : ∑ i, uses C (.input i) * b (.input i) ≤ reads C e :=
    sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (residual_input hp _)
  have hg : (∑ g, uses C (.gate g) * b (.gate g)) ≤
      (∑ g, (uses C (.gate g) - 1) * b (.gate g)) + ∑ g, b (.gate g) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    exact (Nat.mul_le_mul_right _ (show uses C (.gate g) ≤ uses C (.gate g) - 1 + 1
      by omega)).trans_eq (by rw [Nat.add_mul,Nat.one_mul])
  have ho : outputSize C e A P x ≤ b (C.outputs 0) := output_le hp
  change (∑ w ∈ P, m w) + outputSize C e A P x ≤
    reads C e + ∑ g, (uses C (.gate g) - 1) * b (.gate g)
  omega

lemma Schedule.saved_gate (hf : Schedule C e R t A F) (hp : Projection e)
    (hs : signals C ⊆ R) (hx : x ∈ A) (g : Fin C.size) :
    (uses C (.gate g) - 1) * residualSize C e A (F x) x (.gate g) +
      (if Wire.gate g ∈ F x then uses C (.gate g) - 1 else 0) * t ≤
    (uses C (.gate g) - 1) * min t (least C e (.gate g) A) := by
  have hu : localSize C e A (F x) x (.gate g) ≤ least C e (.gate g) A :=
    least_mono hp _ (filter_subset _ _)
  by_cases hg : Wire.gate g ∈ F x
  · have hh := ((hf x hx _).mp hg).2
    simp [residualSize,hg,min_eq_left (hh.le.trans hu)]
  rw [residualSize,ite_eq_right hg,ite_eq_right hg,Nat.zero_mul,add_zero]
  by_cases hr : g ∈ shared C
  · refine Nat.mul_le_mul_left _ (le_min (not_lt.mp fun h => ?_) hu)
    exact hg ((hf x hx _).mpr ⟨hs (mem_image_of_mem _ hr),h⟩)
  have hh := mt (mem_shared _).mpr hr
  simp [show uses C (.gate g) - 1 = 0 by omega]

theorem Schedule.capped (hf : Schedule C e R t A F) (hp : Projection e)
    (ht : 1 ≤ t) (hs : signals C ⊆ R) (hx : x ∈ A) :
    spent C e A (F x) x + saved C (F x) * t ≤ cap C e A t := by
  have hh := hf.not_input hp ht hx
  refine (Nat.add_le_add_right (exchange hp hh A x) _).trans ?_
  rw [cap,saved,selected_cost hh,sum_mul,add_assoc,← sum_add_distrib]
  exact Nat.add_le_add_left (sum_le_sum fun g _ => hf.saved_gate hp hs hx g) _


end QGCT.Quantum.SatTrail
