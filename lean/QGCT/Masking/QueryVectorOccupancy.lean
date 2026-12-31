module

public import QGCT.Masking.QueryVectorUncovered

/-!
# At the coarse precision endpoint at most one output row can be missing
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

theorem Synchronous.symm (h : Synchronous k F G) : Synchronous k G F := by
  intro d hd xs
  obtain ⟨e,he⟩ := h d hd xs
  exact ⟨e.symm,fun a i => by simpa using (he (e.symm a) i).symm⟩

theorem tv_symm (R : Reader (BitString m) n j c) (P : Policy m d) :
    tv R P F G = tv R P G F := by
  rw [tv,tv]
  exact congrArg (· / (2*((2:ℝ)^n)^c)) (sum_congr rfl fun _ _ => abs_sub_comm ..)

theorem Comparison.symm (h : Comparison k x ε y δ F G) : Comparison k x ε y δ G F where
  synchronous := h.synchronous.symm
  powers I c d R S hs test ht := by rw [abs_sub_comm];exact h.powers I c d R S hs test ht
  policy m c d R P hp := by rw [tv_symm];exact h.policy m c d R P hp
  effect m c t R E L hE hl := by rw [abs_sub_comm];exact h.effect m c t R E L hE hl
  adaptive m c d l R P hc hl := by rw [tv_symm];exact h.adaptive m c d l R P hc hl
  coherent m c t R E ht := by rw [abs_sub_comm];exact h.coherent m c t R E ht

theorem Comparison.occupancy (h : Comparison k x ε y δ F G) (hc : 2*(c:ℝ)≤x) :
    1-ε/2 ≤ (1-(#(uncovered F G):ℝ)/2^n)^c := by
  have hs : (Parallel.occupancy G c).Supports {origin n} (fun z => z ()) :=
    fun _ _ hh => hh () (mem_singleton_self _)
  have hh := h.powers Unit c 1 _ _ (by simpa using hc) _ hs
  rw [observed_occupied,observed_occupied,uncovered_empty,card_empty,Nat.cast_zero,
    sub_zero,pow_one,pow_one,pow_one,div_le_iff₀ (by positivity)] at hh
  have he : 1-(#(uncovered F G):ℝ)/2^n =
      ((2:ℝ)^n-#(uncovered F G))/2^n := by
    rw [sub_div,div_self (by positivity)]
  rw [he,div_pow,le_div_iff₀ (by positivity)]
  linarith only [(abs_le.mp hh).1]

theorem Comparison.missing (h : Comparison k x ε y δ F G)
    (hx : 8≤x) (he : ε≤1/2) (hv : ε*2^n ≤ x) : #(uncovered F G) ≤ 1 := by
  let c := ⌊x/2⌋₊
  have hc : 2*(c:ℝ) ≤ x := by
    linarith only [Nat.floor_le (by linarith : 0≤x/2)]
  have hl : 3*x ≤ 8*(c:ℝ) := by
    have hh : x/2 < (c:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hh,hx]
  have hu : (#(uncovered F G):ℝ)/2^n ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast uncovered_le F G
  have hh := Noise.scaled_bernoulli (by positivity) hu
    (show ε/2≤1 by linarith only [he]) (h.occupancy hc)
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hh
  by_contra! hq
  have hq' : 2 ≤ (#(uncovered F G):ℝ) := by exact_mod_cast hq
  have hb := mul_le_mul (mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (α:=ℝ) c))
    (show 3/4≤1-ε/2 by linarith only [he]) (by norm_num) (by positivity)
  linarith only [hx,hv,hl,hh,hb]

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
