module

public import QGCT.Masking.QuerySparsePositive

/-!
# A necessary inequality for arbitrary precision and support profiles

A maximizing pair at each width gives a polynomial upper bound on
the radius of any indistinguishable edit ball about an inexpensive
reference. This avoids regularity assumptions on the support schedule.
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

open QGCT.Voting

theorem scale_sq (n l : ℕ) : Oscillation.scale n l ^ 2 = ((2:ℝ)^n)^l := by
  have he : Oscillation.scale n l = Oscillation.scale n 1 ^ l := by
    rw [Oscillation.scale,Oscillation.scale,one_mul,mul_comm l n,pow_mul]
  rw [he,← pow_mul,mul_comm l,pow_mul,Oscillation.scale_one_sq]

theorem amount_sq (t q : ℕ) : amount t q (fun _ => 0) ^ 2 = (2:ℝ)^(q + 4*t) := by
  rw [amount,mul_pow,Real.sq_sqrt (by positivity)]
  simp only [sum_const_zero,Nat.add_zero,← pow_mul,← pow_add]
  congr 1
  omega

def priceBound (n t l r : ℕ) := Oscillation.weight n (2*t) l * r

theorem undetected (he : 0 ≤ ε) (hr : (r:ℝ) ≤ Oscillation.scale n 1)
    (hh : (2:ℝ)^(q+4*t) * (priceBound n t l r:ℝ)^2 ≤ ε^2*((2:ℝ)^n)^(l+2)) :
    ∃ f g : BooleanFunction n, size g ≤ Oscillation.cost n (2*t) ∧
      Agrees f g (l+1) t q ε ∧ r ≤ classExponent n (batchSize f) := by
  obtain ⟨f,g,hg,hf,hE⟩ := Oscillation.lower (2*t) l hr
  refine ⟨f,g,hg,fun E h => ?_,hf⟩
  rw [Dense.distance,abs_sub_comm,div_le_iff₀ (by positivity)]
  have hp := Oscillation.scale_pos n l
  apply (h.bound.control (by positivity) hE).trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,amount_sq,mul_pow ε,scale_sq,← pow_mul _ (l+1)]
  unfold priceBound at hh
  rw [Nat.cast_mul] at hh
  have hi := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ ((2:ℝ)^n)^l)
  rw [mul_assoc _ _ (_^l),mul_assoc _ _ (_^l),← pow_add,show l+2+l=(l+1)*2 by omega] at hi
  exact hi

theorem maximal (n t l q : ℕ) (ε : ℝ) :
    ∃ f g : BooleanFunction n, size g ≤ Oscillation.cost n (2*t) ∧
      (0 ≤ ε → Agrees f g (l+1) t q ε) ∧
      ∀ u v : BooleanFunction n, size v ≤ Oscillation.cost n (2*t) → Agrees u v (l+1) t q ε →
        classExponent n (batchSize u) ≤ classExponent n (batchSize f) := by
  let S := {u : BooleanFunction n | ∃ v : BooleanFunction n, size v ≤ Oscillation.cost n (2*t) ∧
    (0 ≤ ε → Agrees u v (l+1) t q ε)}
  obtain ⟨v,hv,_⟩ := Oscillation.reference n (2*t)
  have hs : v ∈ S := ⟨v,hv,fun he E _ => by simpa [Dense.distance] using he⟩
  obtain ⟨f,⟨g,hg,h⟩,hm⟩ := Set.exists_max_image S (fun f => classExponent n (batchSize f))
    (Set.toFinite _) ⟨v,hs⟩
  exact ⟨f,g,hg,h,fun u w hw hu => hm u ⟨w,hw,fun _ => hu⟩⟩

variable {T Q : ℕ → ℕ} {e : ℕ → ℝ}

def Keeps (l : ℕ) (T Q : ℕ → ℕ) (e : ℕ → ℝ) :=
  Magnitude.Preserves (Checks (fun _ => l) T Q e) size ∨
    Magnitude.Preserves (Checks (fun _ => l) T Q e) batchSize

theorem Keeps.free (h : Keeps l T Q e) : Free.Keeps (fun _ => l+1) T e :=
  h.imp (fun hs f g he => hs f g (he.mono fun _ hn E _ => hn E))
    (fun hs f g he => hs f g (he.mono fun _ hn E _ => hn E))

theorem Keeps.necessary (h : Keeps l T Q e) (he : ∀ᶠ n in atTop, 0 ≤ e n)
    (ht : PolynomiallyBounded T) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
      ∀ᶠ n in atTop, e n^2*((2:ℝ)^n)^(l+2) < (2:ℝ)^(Q n+4*T n) * p n := by
  choose F G hg hu hm using fun n => maximal n (T n) l (Q n) (e n)
  have hD : PolynomiallyBounded (fun n => 2*T n) := by fun_prop
  have hG := (Oscillation.poly hD).1.mono_of_le hg
  have hC : ∀ᶠ n in atTop, Agrees (F n) (G n) (l+1) (T n) (Q n) (e n) :=
    he.mono fun n hn => hu n hn
  have hF : PolynomiallyBounded (fun n => batchSize (F n)) := by
    rcases h with h|h
    · exact batch_poly_of_size ((h F G hC).mpr hG)
    exact (h F G hC).mpr (batch_poly_of_size hG)
  let R n := classExponent n (batchSize (F n)) + 1
  have hR : PolynomiallyBounded R := by
    have hh := classExponent_poly hF
    unfold R
    fun_prop
  have hp : PolynomiallyBounded (fun n => priceBound n (T n) l (R n)^2) := by
    have hw := Oscillation.weight_poly hD l
    unfold priceBound
    fun_prop
  refine ⟨_,hp,?_⟩
  have hs : 1 < Real.sqrt 2 := by
    apply lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  filter_upwards [he,Noise.growth_geometric hR hs] with n hn hr
  have hh : (R n:ℝ) ≤ Oscillation.scale n 1 := by simpa [Oscillation.scale] using hr
  rw [Nat.cast_pow]
  by_contra! hu
  obtain ⟨u,v,hv,hx,hy⟩ := undetected hn hh hu
  exact Nat.not_succ_le_self _ (hy.trans (hm n u v hv hx))

end Coherent.Sparsify

end QGCT.Masking
