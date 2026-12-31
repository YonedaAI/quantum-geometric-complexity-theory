module

public import QGCT.Masking.QueryJointEndpoint
public import QGCT.Masking.QueryClassicalSim

/-!
# Uniform precision bounds down to a single starting coordinate

With fewer than sixteen possible initial coordinates, a deterministic
simulation already sees every classical decision. Above this constant,
compress the phase test with the full available budget.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Sparsify

open Coherent.Dense (Support)
open Coherent.Dense.Quadratic (Sparse amount)

variable {n m l c k t s q r : ℕ} {f g : BooleanFunction n} {ε a b w : ℝ}

theorem simulate_sparse (P : Cycles.Policy n m) (w : BitString m → Bool) (t q : ℕ) :
    Sparse (ClassicalPath.simulate P w t) q (fun _ => 0) := by
  refine ⟨?_,fun j _ i => ?_⟩
  · change Support (ClassicalPath.start P) q
    simp [Support,ClassicalPath.start,Cslib.Quantum.ket,Finset.filter_eq',one_le_pow₀]
  suffices hh : ∀ i : ClassicalPath.Place n m, Support (ClassicalPath.action P j
    (EuclideanSpace.basisFun (ClassicalPath.Place n m) ℂ i)) 0 from hh i
  intro i
  rw [EuclideanSpace.basisFun_apply,ClassicalPath.action,EuclideanSpace.piLpCongrLeft_single]
  simp [Support,Finset.filter_eq']

theorem Agrees.adaptive (h : Agrees f g c t q ε) : Cycles.Adaptive f g c t ε := by
  intro m hm P
  rw [← ClassicalPath.optimum f g c (ClassicalPath.follows _ _ hm)]
  exact h.symm _ (simulate_sparse ..)

def threshold (n l q : ℕ) (ε : ℝ) :=
  (ε * 2^n)^2 * (((2:ℝ)^n)^l / min ((2^n)^l) (2^q))

theorem threshold_bound (h : threshold n l q ε ≤ a) :
    (ε*2^n)^2 * ((2:ℝ)^n)^l ≤ a*min ((2^n)^l) (2^q) := by
  rw [threshold,← mul_div_assoc,div_le_iff₀ (by positivity)] at h
  exact h

theorem Agrees.uniform (h : Agrees f g (l+1) t q ε) (he : 0 ≤ ε)
    (hw : r ≤ 2^n) (ht : (2*r)*k ≤ t) (ha : threshold n l q ε ≤ a)
    (hr : 16*16384^2*a < (r:ℝ)) : Protected f g l k := by
  have hb := threshold_bound ha
  have ha' : 0 ≤ a := le_trans (by unfold threshold; positivity) ha
  rcases lt_or_ge q 4 with hq|hq
  · have hh := h.adaptive.fixed.close (2*(r*k)) (by rwa [← mul_assoc])
    apply protected_of_close hh le_rfl hw (by positivity)
    have hu := hb.trans (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hq.le)) ha')
    have hc : 256*((ε * 2^n)^2 * ((2:ℝ)^n)^l) < (r:ℝ) := by
      linarith only [hu,hr,ha']
    rw [pow_succ]
    convert mul_lt_mul_of_pos_right hc (by positivity : 0 < ((2:ℝ)^n)^l) using 1
    ring
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hp : 0 < (r:ℝ) := lt_of_le_of_lt (by positivity) hr
  have hp' : 0 < r := by exact_mod_cast hp
  let s := min ((2^n)^l) (2^j)
  have hs : 0 < s := by unfold s; positivity
  have hu : min (((2:ℝ)^n)^l) (2^(j+4)) ≤ 16*s := by
    rw [pow_add]
    unfold s
    push_cast
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 16)]
    exact min_le_min (le_mul_of_one_le_left (by positivity) (by norm_num)) (by linarith)
  apply h.protected (le_trans (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_left r (by decide : 0 < 2))) ht) hw hs
    ((min_le_left ..).trans (Nat.le_mul_of_pos_left _ hp')) (min_le_right ..)
  linarith only [hb.trans (mul_le_mul_of_nonneg_left hu ha'),
    mul_lt_mul_of_pos_left hr (by positivity : (0:ℝ) < s)]

end Coherent.Sparsify

end QGCT.Masking
