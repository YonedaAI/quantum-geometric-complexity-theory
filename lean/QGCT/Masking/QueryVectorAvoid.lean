module

public import QGCT.Masking.QueryVectorFibers

/-!
# A binary linear family avoiding any prescribed set of bad nonzero payloads
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable {x y δ : ℝ}
open Cycles (Policy)

variable {A W : ℕ → ℕ} {u a : ℝ}

variable {D : ℕ → ℕ}

def add (F G : BitString n → BitString j) : BitString n → BitString j :=
  fun x => shift (F x) (G x)

def Additive (T : BitString d → Payload j) :=
  ∀ x y, T (shift x y) = add (T x) (T y)

theorem Additive.zero {T : BitString d → Payload j} (h : Additive T) :
    T (origin d) = blank j j := by
  have hh := h (origin d) (origin d)
  rw [shift_origin] at hh
  exact hh.trans (by funext x i;simp [add,shift,blank,origin])

theorem Additive.injective {T : BitString d → Payload j} (h : Additive T)
    (h0 : ∀ x, x ≠ origin d → T x ≠ blank j j) : Function.Injective T := by
  intro x y he
  by_contra hn
  apply h0 (shift x y) (fun hxy => hn ((Noise.shift_to_zero x y).mp hxy))
  rw [h x y,he]
  funext z i
  simp [add,shift,blank,origin]

theorem avoid (B : Finset (Payload j)) (hd : 2^d * #B ≤ (2^j)^(2^j)) :
    ∃ T : BitString d → Payload j, Additive T ∧
      ∀ x, x ≠ origin d → T x ∉ B := by
  induction d with
  | zero =>
    refine ⟨fun _ => blank j j,fun x y => ?_,fun x h => (h (Subsingleton.elim _ _)).elim⟩
    funext a i
    simp [blank,origin,add,shift]
  | succ d ih =>
    have hp : 0 < (2^j)^(2^j) := by positivity
    rw [pow_succ,mul_right_comm] at hd
    have hu : 2^d * #B < (2^j)^(2^j) := by omega
    obtain ⟨T,hT,ht⟩ := ih hu.le
    let S := univ.biUnion fun x => B.image (add (T x))
    have hs : #S ≤ 2^d * #B := by
      apply (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))).trans
      simp [BitString]
    have hc : #S < #(univ : Finset (Payload j)) := by
      simpa [Payload,BitString] using hs.trans_lt hu
    obtain ⟨U,_,hU⟩ := exists_mem_notMem_of_card_lt_card hc
    let F (x : BitString (d+1)) := if x 0 then add (T (Noise.rest x)) U else T (Noise.rest x)
    refine ⟨F,?_,?_⟩
    · intro x y
      funext z i
      simp only [F,Noise.rest_shift,hT _ _]
      rw [show shift x y 0 = (y 0 ^^ x 0) from rfl]
      cases x 0 <;> cases y 0 <;> simp [add,shift,Bool.xor_left_comm,Bool.xor_comm]
    intro x hx hF
    by_cases he : x 0 = true
    · apply hU
      refine mem_biUnion.mpr ⟨Noise.rest x,mem_univ _,mem_image.mpr ⟨F x,hF,?_⟩⟩
      funext z i
      simp [F,he,add,shift]
    have hr : Noise.rest x ≠ origin d := by
      intro hn
      apply hx
      funext i
      cases i using Fin.cases with
      | zero => exact Bool.eq_false_iff.mpr he
      | succ i => exact congrFun hn i
    apply ht _ hr
    simpa [F,he] using hF

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
