module

public import QGCT.Masking.QuerySignalComplete

/-!
# Sensitivity of a powered adaptive transcript to arbitrary edits
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

open Cycles (Policy row outcomes)

def footprint (P : Policy n d) := univ.biUnion fun y => univ.image (P.addr y)

theorem footprint_mem (P : Policy n d) (y : BitString d) (i : Fin d) :
    P.addr y i ∈ footprint P :=
  mem_biUnion.mpr ⟨y,mem_univ _,mem_image_of_mem _ (mem_univ _)⟩

theorem footprint_size (P : Policy n d) : #(footprint P) ≤ 2^d*d := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun y _ => card_image_le (f := P.addr y) (s := univ))).trans
  simp [BitString]

theorem fixed_footprint (xs : Fin d → BitString n) :
    #(footprint (Policy.fixed xs)) ≤ d := by
  apply (card_le_card (t := univ.image xs) ?_).trans (card_image_le.trans (by simp))
  intro x hx
  obtain ⟨_,_,hh⟩ := mem_biUnion.mp hx
  exact hh

theorem sum_coordinate_cost (c : ℕ) (w : BitString n → ℝ) :
    (∑ a : Fin c → BitString n, ∑ i, w (a i))*2^n = c*(∑ u, w u)*(2^n)^c := by
  induction c with
  | zero => simp
  | succ c ih =>
    let e := Fin.consEquiv (fun _ : Fin (c+1) => BitString n)
    rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
    have hh (x : BitString n) (a : Fin c → BitString n) :
        (∑ i, w (e (x,a) i)) = w x + ∑ i, w (a i) := by
      rw [Fin.sum_univ_succ]
      simp [e]
    simp only [hh,sum_add_distrib,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_sum]
    push_cast
    rw [add_mul,mul_assoc (2^n:ℝ),ih]
    ring

def discrepancies (S : Finset (BitString n)) (f g : BooleanFunction n) (u : BitString n) : ℝ :=
  ∑ x ∈ S, if translates f u x = translates g u x then 0 else 1

theorem discrepancy_sum (S : Finset (BitString n)) (f g : BooleanFunction n) :
    ∑ u, discrepancies S f g u = #S*(Noise.edits f g:ℝ) := by
  have hh (x : BitString n) :
      (∑ u, if translates f u x = translates g u x then (0:ℝ) else 1) = Noise.edits f g := by
    rw [edits_sum,Nat.cast_sum]
    apply Fintype.sum_equiv (Rigidity.translate x)
    intro u
    rw [Rigidity.translate_apply,shift_comm x u]
    unfold translates
    split_ifs <;> simp
  unfold discrepancies
  rw [sum_comm]
  simp only [hh,sum_const,nsmul_eq_mul]

theorem transcript_mass (P : Policy n d) (f : BooleanFunction n) (a : Fin c → BitString n) :
    (∑ y, if outcomes f c (P.addr y) a = y then (1:ℝ) else 0) = 1 := by
  obtain ⟨z,hz,hu⟩ := P.path (row f c a)
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · exact ite_eq_left (funext hz)
  intro y _ hy
  exact ite_eq_right fun h => hy (hu y (fun i => congrFun h i))

end Coherent.Quotients.Fusion

end QGCT.Masking
