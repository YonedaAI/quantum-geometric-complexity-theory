module

public import QGCT.Agreement.Cell
public import QGCT.Masking.QueryEntropyProjection

/-!
# Weighted occupancy under a short list of parity checks
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Agreement

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Masking QGCT.Masking.Rigidity QGCT.Masking.Coherent
open QGCT.Moments QGCT.Voting

variable {n m k d : ℕ} {I : Type*} [Fintype I]

open Interpolation

def mass (v : I → ℝ) := ∑ i, |v i|

def load (P : I → BitString k) (v : I → ℝ) :=
  ∑ y, (#(part P y) : ℝ) * weight P v y

theorem total_weight (P : I → BitString k) (v : I → ℝ) :
    ∑ y, weight P v y = mass v :=
  sum_fiberwise univ P (fun i => |v i|)

theorem load_eq (P : I → BitString k) (v : I → ℝ) :
    load P v = ∑ i, ∑ j, if P j = P i then |v i| else 0 := by
  rw [load,← sum_fiberwise univ P (fun i => ∑ j, if P j = P i then |v i| else 0)]
  refine sum_congr rfl fun y _ => ?_
  rw [weight,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2,← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem projection_count {x y : BitString d} (h : x ≠ y) (k : ℕ) :
    2^k * (∑ W : Fin k → BitString d,
      if project W x = project W y then (1:ℕ) else 0) =
    Fintype.card (Fin k → BitString d) := by
  let f (i : Fin k) (w : BitString d) :=
    if Amplifier.character w x = Amplifier.character w y then (1:ℕ) else 0
  have he (i : Fin k) : 2 * (∑ w, f i w) = Fintype.card (BitString d) := by
    simpa [f] using Entropy.average false false h
  have hu (W : Fin k → BitString d) :
      (if project W x = project W y then (1:ℕ) else 0) = ∏ i, f i (W i) := by
    change _ = ∏ i, if project W x i = project W y i then (1:ℕ) else 0
    rw [prod_ite_zero]
    simp [funext_iff]
  have ht := prod_congr (s₁ := univ) rfl (fun i _ => he i)
  rw [prod_mul_distrib,Fintype.prod_sum] at ht
  simp only [prod_const,card_univ,Fintype.card_fin] at ht
  simp only [hu,Fintype.card_fun,Fintype.card_fin]
  simpa [BitString] using ht

omit [Fintype I] in
theorem compare_pair (x : I → BitString d) (hx : Function.Injective x)
    (k : ℕ) (i j : I) (a : ℝ) :
    (2:ℝ)^k * (∑ W : Fin k → BitString d,
      if project W (x j) = project W (x i) then a else 0) =
      Fintype.card (Fin k → BitString d) * (a + if j = i then (2^k-1)*a else 0) := by
  by_cases h : j = i
  · subst j
    simp only [ite_true,sum_const,card_univ,nsmul_eq_mul]
    ring
  have ht : (2:ℝ)^k * (∑ W : Fin k → BitString d,
      if project W (x j) = project W (x i) then (1:ℝ) else 0) =
      Fintype.card (Fin k → BitString d) := by
    exact_mod_cast projection_count (hx.ne h) k
  simpa only [mul_assoc,sum_mul,ite_mul,ite_eq_right h,one_mul,zero_mul,add_zero] using congrArg (fun z : ℝ => z*a) ht

theorem load_average (x : I → BitString d) (hx : Function.Injective x)
    (k : ℕ) (v : I → ℝ) :
    (2:ℝ)^k * (∑ W : Fin k → BitString d, load (project W ∘ x) v) =
      Fintype.card (Fin k → BitString d) * (((2:ℝ)^k-1+Fintype.card I)*mass v) := by
  simp only [load_eq,Function.comp_apply]
  rw [sum_comm,mul_sum,mass,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,mul_sum]
  simp only [compare_pair x hx,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true]
  ring

theorem split_load (x : I → BitString d) (hx : Function.Injective x)
    (k : ℕ) (v : I → ℝ) :
    ∃ W : Fin k → BitString d, (2:ℝ)^k * load (project W ∘ x) v ≤
      ((2:ℝ)^k-1+Fintype.card I)*mass v := by
  by_contra! h
  have hl := sum_lt_sum_of_nonempty univ_nonempty fun W _ => h W
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,load_average x hx] at hl
  exact hl.false
end QGCT.Agreement
