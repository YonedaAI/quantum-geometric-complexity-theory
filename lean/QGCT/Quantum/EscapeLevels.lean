module

public import QGCT.Quantum.EscapeSurvival

/-!
# A thin transition and the high fan-out exceptions

In k successive layers at least one transition has size at most G/k. At most 2G/k gates have fan-out above k, by the input slot bound.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Escape

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)


def transition (A : Finset (Gain C (arcInputs m))) (k t : ℕ) :=
  layer A k (t+1) \ layer A k t

theorem cut (A : Finset (Gain C (arcInputs m))) (hk : 0 < k) :
    ∃ t < k, k*(transition A k t).card ≤ C.size := by
  by_contra! h
  have grow (s : ℕ) (hs : s ≤ k) : s*(C.size+1) ≤ k*(layer A k s).card := by
    induction s with
    | zero => simp
    | succ s ih =>
      have he : (transition A k s).card + (layer A k s).card = (layer A k (s+1)).card :=
        card_sdiff_add_card_eq_card layer_mono
      rw [Nat.succ_mul,← he,mul_add k,add_comm (k*_)]
      exact Nat.add_le_add (ih (by omega)) (h s hs)
  have hc : (layer A k k).card ≤ C.size := (card_le_univ _).trans_eq (Fintype.card_fin _)
  exact Nat.not_succ_le_self _ ((Nat.le_of_mul_le_mul_left (grow k le_rfl) hk).trans hc)

def large (C : Circuit signature (m*m) 1) (k : ℕ) :=
  univ.filter fun g => k < (users C g).card

lemma large_bound (C : Circuit signature (m*m) 1) (k : ℕ) :
    k*(large C k).card ≤ 2*C.size := by
  calc
    _ = ∑ _ ∈ large C k, k := by simp [mul_comm]
    _ ≤ ∑ g ∈ large C k, (users C g).card := sum_le_sum fun g hg => (mem_filter.mp hg).2.le
    _ = ∑ h, (slots C (large C k) h).card := by
      unfold users readers slots
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _ : Fin C.size, 2 := sum_le_sum fun _ _ => slot_bound _ _
    _ = _ := by simp [mul_comm]

end QGCT.Quantum.Escape
