module

public import QGCT.Periodic.Spectrum

/-!
# Recovering integrality from consecutive measurements

The amplitudes may be arbitrary complex numbers. Eliminate one mode by
a twisted difference, then use the inverse of its root of unity to go
back one step. All the operations preserve algebraic integers.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


variable {W : Type*} {n : ℕ}

def wave (s : Finset W) (z a : W → ℂ) (t : ℕ) : ℂ := ∑ i ∈ s, a i * z i ^ t

theorem recover_closed (P : ℂ → Prop) (h0 : P 0)
    (hs : ∀ {x y}, P x → P y → P (x-y))
    (hm : ∀ {z x : ℂ}, z ^ n = 1 → P x → P (z * x))
    (hn : 0 < n) (s : Finset W) {z : W → ℂ} (hz : ∀ i, z i ^ n = 1)
    (a : W → ℂ) (hi : ∀ t, 0 < t → t ≤ s.card → P (wave s z a t)) :
    P (wave s z a 0) := by
  induction s using Finset.induction_on generalizing a with
  | empty => rw [wave,sum_empty]; exact h0
  | @insert i s his ih =>
    let b := fun j => a j * (z j - z i)
    have he (t : ℕ) : wave s z b t =
        wave (insert i s) z a (t+1) - z i * wave (insert i s) z a t := by
      unfold wave
      rw [mul_sum,← sum_sub_distrib,sum_insert his,pow_succ]
      have hi' : a i * (z i ^ t * z i) - z i * (a i * z i ^ t) = 0 := by ring
      rw [hi',zero_add]
      refine sum_congr rfl fun j _ => ?_
      rw [pow_succ]
      unfold b
      ring
    rw [card_insert_of_notMem his] at hi
    have hb := ih b (fun t ht hl => by
      rw [he t]
      exact hs (hi _ (by omega) (by omega)) (hm (hz i) (hi _ ht (by omega))))
    have hh : (z i ^ (n-1)) ^ n = 1 := by
      rw [← pow_mul,mul_comm,pow_mul,hz,one_pow]
    have hd := hm hh (hs (hi 1 (by omega) (by omega)) hb)
    rw [he 0,zero_add,sub_sub_cancel,← mul_assoc,← pow_succ,Nat.sub_add_cancel hn,hz,one_mul] at hd
    exact hd

theorem recover (hn : 0 < n) (s : Finset W) {z : W → ℂ} (hz : ∀ i, z i ^ n = 1)
    (a : W → ℂ) (hi : ∀ t, 0 < t → t ≤ s.card → IsIntegral ℤ (wave s z a t)) :
    IsIntegral ℤ (wave s z a 0) := by
  apply recover_closed (fun x => IsIntegral ℤ x) isIntegral_zero
    (fun hx hy => hx.sub hy) _ hn s hz a hi
  intro u x hu hx
  exact (IsIntegral.of_pow hn (by rw [hu]; exact isIntegral_one) : IsIntegral ℤ u).mul hx

variable [Fintype W] [DecidableEq W] {U : Matrix W W ℂ}

theorem amplitudes (hn : 0 < n) (hu : U ^ n = 1) (u v : W → ℂ) (c : ℂ) :
    ∃ z a : W → ℂ, (∀ i, z i ^ n = 1) ∧
      ∀ t : ℕ, wave univ z a t = c * (star u ⬝ᵥ (U ^ t) *ᵥ v) := by
  obtain ⟨b,z,hp,hz⟩ := modes hn.ne' hu
  refine ⟨z,fun i => c * (b.repr v i * (star u ⬝ᵥ b i)),hp,fun t => ?_⟩
  have he : U ^ t *ᵥ v = ∑ i, b.repr v i • (z i ^ t • b i) := by
    calc
      _ = (U ^ t).mulVecLin (∑ i, b.repr v i • b i) := by rw [b.sum_repr,mulVecLin_apply]
      _ = _ := by
        rw [mulVecLin_pow,map_sum]
        exact sum_congr rfl fun i _ => by rw [map_smul,(hz i).pow_apply]
  rw [he,dotProduct_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem extends_left (hn : 0 < n) (hu : U ^ n = 1) (u v : W → ℂ) (c : ℂ)
    (hi : ∀ t : ℕ, 0 < t → t ≤ Fintype.card W → IsIntegral ℤ (c * (star u ⬝ᵥ (U ^ t) *ᵥ v))) :
    IsIntegral ℤ (c * (star u ⬝ᵥ v)) := by
  obtain ⟨z,a,hz,he⟩ := amplitudes hn hu u v c
  have h := recover hn univ hz a (fun t ht hl => by
    rw [he]
    exact hi t ht (by simpa using hl))
  rwa [he,pow_zero,one_mulVec] at h

end QGCT.Marked
