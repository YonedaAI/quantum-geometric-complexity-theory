module

public import QGCT.Continuum.Frames

/-!
# Cancellation of phase drift without a subsequence
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion QGCT.Control

open QGCT.Ensemble

namespace QGCT.Continuum

open scoped Matrix.Norms.L2Operator
open Filter Topology CStarRing NormedSpace

def c := 1 - 2*phase

theorem conj_c : conj c = -c := by simp [c,phase_conj,map_ofNat]; ring

theorem c_ne : c.im ≠ 0 := by
  simp [c,phase_nonreal]

def V (n : ℕ) := W (n+1) * (Z * W (n+1) * Z)

theorem V_word (n : ℕ) : V n ∈ programs := programs.mul_mem (W_word _)
  (programs.mul_mem (programs.mul_mem Z_word (W_word _)) Z_word)

def correction (n : ℕ) (t : Site) :=
  frame (c + (phase^2-1)*(x n t:ℂ)) (-c * b (n+1) t)

def H := frame c 0

theorem cancel (n : ℕ) (t : Site) :
    V n t - 1 = x n t • correction n t := by
  have he : W (n+1) t = frame (a (n+1) t) (b (n+1) t) := (W_special _ _).shape
  have hb : b (n+1) t * conj (b (n+1) t) =
      (x n t:ℂ) * (1-(x n t:ℂ)) := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_mul,← logistic]
    rw [x,Complex.ofReal_pow,mul_comm,Complex.conj_mul']
  change W (n+1) t * (Z t * W (n+1) t * Z t) - 1 = _
  rw [he,Z_frame,frame_mul,← frame_id,frame_sub,correction,frame_scale,
    a_recur,map_neg,mul_neg,hb]
  congr 1
  · unfold c; ring
  simp [phase_conj,c]
  ring

theorem correction_limit (t : Site) :
    Tendsto (fun q : ℕ × Site => correction q.1 q.2) (track t) (𝓝 H) := by
  apply frame_limit
  · have hx := Complex.continuous_ofReal.continuousAt.tendsto.comp (x_joint t)
    simpa using ((hx.const_mul (phase^2-1)).const_add c)
  simpa using (b_joint t).const_mul (-c)

theorem V_limit : Tendsto V atTop (𝓝 1) := by
  apply along
  intro t
  apply tendsto_sub_nhds_zero_iff.mp
  have hv := (x_joint t).smul (correction_limit t)
  rw [zero_smul] at hv
  exact hv.congr fun q => (cancel q.1 q.2).symm

end QGCT.Continuum
