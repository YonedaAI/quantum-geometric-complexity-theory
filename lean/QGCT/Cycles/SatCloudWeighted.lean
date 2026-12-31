module

public import QGCT.Cycles.SatCloudPolynomials

/-!
# The parity error set determines low-order polynomials

If a real score of order k predicts parity or its complement on the
support of an order r polynomial, and k+2r<d, that polynomial vanishes.
Both a signed square and a signed weighted square are used so that ties
at the zero threshold need no perturbation.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace PolynomialPanel

theorem low_phase {g : Word → ℝ} (h : Low d k g) (hk : k < d) :
    ∑ u : BitString d, orientation (bitParity u) * g (List.ofFn u) = 0 := by
  cases d with
  | zero => omega
  | succ d =>
    have he := (h.mono (by omega : k ≤ d)).alternating (word_layout d)
      (fun _ => List.length_ofFn)
    have ho (b : Bool) (s : ℝ) : orient b s = orientation b * s := by
      cases b <;> simp [orient,orientation]
    simpa only [ho] using he

def mistakes (v : BitString d → Bool) (b : Bool) :=
  univ.filter fun u => v u ≠ (bitParity u ^^ b)

theorem phase_transfer {v : BitString d → Bool} {b : Bool} {y : BitString d → ℝ}
    (hz : ∀ u ∈ mistakes v b, y u = 0)
    (he : ∑ u, orientation (bitParity u) * y u = 0) :
    ∑ u, orientation (v u) * y u = 0 := by
  have he' (u : BitString d) :
      orientation (v u) * y u = (if b then -1 else 1) *
        (orientation (bitParity u) * y u) := by
    by_cases h : v u = (bitParity u ^^ b)
    · rw [h]
      cases b <;> cases bitParity u <;> simp [orientation]
    rw [hz u (mem_filter.mpr ⟨mem_univ _,h⟩)]
    simp
  simp only [he',← mul_sum,he,mul_zero]

theorem weighted_zero (v : BitString d → Bool) (y g : BitString d → ℝ)
    (hs : ∀ u, v u = true ↔ 0 < g u)
    (hp : ∀ u, 0 ≤ y u)
    (h₀ : ∑ u, orientation (v u) * y u = 0)
    (h₁ : ∑ u, orientation (v u) * (y u * g u) = 0) :
    ∀ u, y u = 0 := by
  have hn (u) : 0 ≤ orientation (v u) * (y u * g u) := by
    by_cases h : v u = true
    · simpa only [h,orientation,ite_true,one_mul] using
        mul_nonneg (hp u) ((hs u).mp h).le
    have hh := mul_nonpos_of_nonneg_of_nonpos (hp u) (le_of_not_gt (mt (hs u).mpr h))
    simpa [orientation,h] using hh
  have ht (u) (h : v u = true) : y u = 0 := by
    by_contra he
    have hy : 0 < orientation (v u) * (y u * g u) := by
      simpa only [h,orientation,ite_true,one_mul] using
        mul_pos (lt_of_le_of_ne (hp u) (Ne.symm he)) ((hs u).mp h)
    exact h₁.not_gt (sum_pos' (fun w _ => hn w) ⟨u,mem_univ _,hy⟩)
  have he (u) : orientation (v u) * y u = -y u := by
    by_cases h : v u = true
    · rw [ht u h];simp
    simp [orientation,h]
  simp only [he,sum_neg_distrib,neg_eq_zero] at h₀
  exact fun u => (sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp h₀ u (mem_univ _)

theorem unique {v : BitString d → Bool} {g y : Word → ℝ} {b : Bool}
    (hg : Low d k g) (hs : ∀ u, v u = true ↔ 0 < g (List.ofFn u))
    (hy : Low d r y) (hd : k+2*r < d)
    (hz : ∀ u ∈ mistakes v b, y (List.ofFn u) = 0) :
    ∀ u : BitString d, y (List.ofFn u) = 0 := by
  have he := weighted_zero v (fun u => y (List.ofFn u) * y (List.ofFn u))
    (fun u => g (List.ofFn u)) hs (fun _ => mul_self_nonneg _)
    (phase_transfer (b := b) (fun u hu => by simp [hz _ hu])
      (low_phase (hy.mul hy) (by omega)))
    (phase_transfer (b := b) (fun u hu => by simp [hz _ hu])
      (low_phase ((hy.mul hy).mul hg) (by omega)))
  intro u
  exact (mul_self_eq_zero.mp (he u))


def evaluate (r : ℕ) (E : Finset (BitString d)) :
    (ball d r → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun a u := poly a (List.ofFn u.val)
  map_add' a b := by
    funext u
    simp [poly,add_mul,sum_add_distrib]
  map_smul' c a := by
    funext u
    simp [poly,mul_assoc,mul_sum]

theorem evaluation_injective {v : BitString d → Bool} {g : Word → ℝ}
    (hg : Low d k g) (hs : ∀ u, v u = true ↔ 0 < g (List.ofFn u))
    (hd : k+2*r < d) (b : Bool) :
    Function.Injective (evaluate r (mistakes v b)) := by
  intro a c he
  apply sub_eq_zero.mp
  apply poly_faithful
  apply unique (b := b) hg hs (poly_low _) hd
  intro u hu
  have hh := congrFun (show evaluate r (mistakes v b) (a-c) = 0 by
    rw [map_sub,he,sub_self]) ⟨u,hu⟩
  exact hh

theorem mistake_bound {F : BitString d → Word} (hF : Layout F)
    (hl : ∀ u, (F u).length = n) (h : Threshold f n k)
    (hd : k+2*r < d) (b : Bool) :
    (ball d r).card ≤ (mistakes (f ∘ F) b).card := by
  obtain ⟨g,hg,hs⟩ := score hF hl h
  have hi := evaluation_injective (v := f ∘ F) hg hs hd b
  simpa only [Module.finrank_pi,Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective hi

end PolynomialPanel

end CloudGeometry

end QGCT.Cycles
