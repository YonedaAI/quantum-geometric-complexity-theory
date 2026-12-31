module

public import QGCT.Frames.Interior

/-!
# Necessary equalities for a joint rank and norm optimizer
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Frames

open Cslib QGCT.Walsh QGCT.Factorization Matrix
open scoped RealInnerProductSpace

variable {d r m n : ℕ} {ι : Type} [Fintype ι] {a B : ℝ}

variable {θ : ℝ} {A : Board d}

theorem count (d : ℕ) : (↑(univ : Finset (BitString d)).card:ℝ) = 2^d := by
  simp [BitString]

theorem price (h : Budget A B) : pairing A false univ ≤
    (2:ℝ)^d * (B * Real.sqrt (2^d)) := by
  have hp := price_dual h false univ
  rw [count] at hp
  exact hp.trans_eq (by ring)

/-- Equality of both supporting inequalities, including the boundary
at which the norm constraint first becomes inactive. -/
theorem touching {x y z t : ℝ} (hx : 0 ≤ x) (ht : t ≤ 1)
    (hp : z ≤ x*t) (hd : z^2 ≤ x*y) (he : y-2*z = -x*(2*t-t^2)) :
    z = x*t ∧ y = x*t^2 := by
  have ha : 0 ≤ 2*x*(1-t)*(x*t-z) := by
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht)) (sub_nonneg.mpr hp)
  have hh : (z-x*t)^2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    linarith only [congrArg (fun w => x*w) he, ha, hd]
  have hz := sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
  exact ⟨hz, by linarith only [hz, he]⟩

/-- Rank equality in the quadratic support inequality at scale θ. -/
def Tangent (A : Board d) (θ : ℝ) (r : ℕ) :=
  2*θ*pairing A false univ = mass A univ + θ^2 * ((2:ℝ)^d * r)

theorem le_support (A : Board d) (θ : ℝ) (hr : A.rank ≤ r) :
    2*θ*pairing A false univ ≤ mass A univ + θ^2 * ((2:ℝ)^d * r) := by
  have ht : 0 ≤ mass A univ := by unfold mass; positivity
  have h : (pairing A false univ)^2 ≤ (2:ℝ)^d * r * mass A univ := by
    apply (dual A false univ).trans
    rw [← mul_assoc, mul_comm (A.rank:ℝ)]
    have hj : (A.rank:ℝ) ≤ r := by exact_mod_cast hr
    gcongr
  have hs : (θ * pairing A false univ)^2 ≤ θ^2 * ((2:ℝ)^d * r) * mass A univ := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg θ)).trans_eq (by ring)
  linarith only [estimate (by positivity) ht hs]

theorem Tangent.full (h : Tangent A θ r) (ht : 0 < θ) (hr : A.rank ≤ r) :
    A.rank = r := by
  have hs := le_support A θ le_rfl
  have he : (A.rank:ℝ) = r := by
    apply le_antisymm (by exact_mod_cast hr)
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < θ^2 * 2^d)
    unfold Tangent at h
    linarith only [h, hs]
  exact_mod_cast he

theorem necessary (ha : A.rank ≤ r) (hb : Budget A B) (ht : θ ≤ 1)
    (hp : B * Real.sqrt (2^d) = θ*r)
    (he : loss A (exactMatrix false) univ = optimum d r θ) :
    pairing A false univ = (2:ℝ)^d * (B * Real.sqrt (2^d)) ∧ Tangent A θ r := by
  have hm : 0 ≤ mass A univ := by unfold mass; positivity
  have hd : (pairing A false univ)^2 ≤ (2:ℝ)^d * r * mass A univ := by
    apply (dual A false univ).trans
    rw [← mul_assoc, mul_comm (A.rank:ℝ)]
    have hj : (A.rank:ℝ) ≤ r := by exact_mod_cast ha
    gcongr
  have h := price hb
  rw [hp, show (2:ℝ)^d * (θ*r) = 2^d * r * θ by ring] at h ⊢
  rw [expand, count, optimum] at he
  obtain ⟨hz,hy⟩ := touching (by positivity) ht h hd (by linarith only [he])
  refine ⟨hz,?_⟩
  rw [Tangent, hz, hy]
  ring
end QGCT.Frames
