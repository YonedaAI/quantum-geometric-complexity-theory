module

public import QGCT.TensorPricing.Across

/-!
# A uniform finite gap above the perimeter rate

An arbitrary finite network, with any number of Steiner vertices, is
bounded using only the triangle price and the three-site median problem.
All logarithms here are natural. The parameter u is one third of any
nonnegative lower bound on the excess median length.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open Real (log)

namespace QGCT.TensorPricing
open Rounding Triangle

/-- Coordinates of a nondegenerate metric triangle. -/
structure Sites (P : Type*) [PseudoMetricSpace P] where
  site : Fin 3 → P
  leg : Fin 3 → ℝ
  pos : ∀ i, 0 < leg i
  lengths : ∀ i j, i ≠ j → dist (site i) (site j) = leg i + leg j

variable {P : Type*} [PseudoMetricSpace P] {u : ℝ}

namespace Sites

variable (A : Sites P)

def half : ℝ := ∑ i, A.leg i

def Gap (u : ℝ) : Prop := ∀ z : P, A.half + 3*u ≤ ∑ i, dist z (A.site i)

def profile (z : P) : Signal := fun i => dist z (A.site i) - A.leg i

theorem coordinates (z : P) (i j : Fin 3) (h : i ≠ j) :
    0 ≤ A.profile z i + A.profile z j := by
  have h₁ := dist_triangle (A.site i) z (A.site j)
  rw [A.lengths _ _ h, dist_comm (A.site i) z] at h₁
  unfold profile
  linarith

theorem zero_gap : A.Gap 0 := by
  intro z
  have h : 0 ≤ ∑ i, A.profile z i := by
    rw [Fin.sum_univ_three]
    linarith [A.coordinates z 0 1 (by decide),A.coordinates z 0 2 (by decide),
      A.coordinates z 1 2 (by decide)]
  simp only [profile, sum_sub_distrib, sub_nonneg] at h
  simpa [half] using h

theorem admissible (h : A.Gap u) (z : P) : Admissible u (A.profile z) := by
  refine ⟨A.coordinates z,?_⟩
  unfold profile
  rw [sum_sub_distrib, le_sub_iff_add_le, add_comm]
  exact h z

theorem control (z z' : P) (a : Fin 3) :
    |A.profile z a - A.profile z' a| ≤ dist z z' := by
  simp only [profile, sub_sub_sub_cancel_right]
  exact abs_dist_sub_le _ _ _

theorem at_site (i j : Fin 3) :
    A.profile (A.site i) j = if i = j then -A.leg i else A.leg i := by
  by_cases h : i = j
  · subst j; simp [profile]
  simp [profile, h, A.lengths _ _ h]

theorem gap_leg (h : A.Gap u) (i : Fin 3) : u ≤ A.leg i := by
  have he := (A.admissible h (A.site i)).excess
  obtain ⟨j,k,hij,hik,hjk⟩ := other i
  rw [sum3 _ hij hik hjk] at he
  simp only [A.at_site, hij,hik,ite_true,ite_false] at he
  linarith [A.pos i]

theorem arm_le (z : P) (i : Fin 3) : arm (A.profile z) i ≤ A.leg i :=
  max_le (by unfold profile; linarith [dist_nonneg (x := z) (y := A.site i)]) (A.pos i).le

theorem arm_site (j i : Fin 3) :
    arm (A.profile (A.site j)) i = if i = j then A.leg i else 0 := by
  by_cases h : i = j
  · subst j; simp [arm,A.at_site, max_eq_left (A.pos i).le]
  simp [arm,A.at_site,h,Ne.symm h,max_eq_right (neg_nonpos.mpr (A.pos j).le)]

theorem border_site (hu : 0 ≤ u) (h : A.Gap u) (i j : Fin 3) :
    border u (A.profile (A.site i)) j = if i = j then 0 else u := by
  rw [border, A.at_site]
  split
  · exact clamp_zero hu (neg_nonpos.mpr (A.pos _).le)
  exact clamp_full (A.gap_leg h i)

theorem injective : Function.Injective A.site := by
  intro i j hij
  by_contra he
  have h := A.lengths i j he
  rw [hij, dist_self] at h
  linarith [A.pos i,A.pos j]

end Sites

namespace Web

variable {V E K : Type*} {r : ℕ} {W : Web V E K r} {A : Sites P} {p : V → P}

def Placed (W : Web V E K r) (A : Sites P) (p : V → P) : Prop :=
  ∀ i, p (W.mark i) = A.site i

theorem Placed.injective (hp : W.Placed A p) : Function.Injective W.mark := by
  intro i j he
  apply A.injective
  rw [← hp, ← hp, he]

variable [Fintype V] [Fintype E] [DecidableEq E] [Field K]

def charge (W : Web V E K r) (p : V → P) :=
  ∑ e, dist (p (W.src e)) (p (W.dst e)) * log (W.dim e)

def energy (W : Web V E K r) (f : V → Signal) : ℝ :=
  ∑ e, span (f (W.src e)) (f (W.dst e)) * log (W.dim e)

omit [Fintype V] [DecidableEq E] [Field K] in
theorem energy_eq (W : Web V E K r) (f : V → Signal) :
    W.energy f = ∑ i, W.variation (fun v => f v i) := by
  simp only [energy,span,sum_mul,variation]
  rw [sum_comm]

theorem Diagonal.energy_arm (h : W.Diagonal) (hr : 0 < r) (hp : W.Placed A p) :
    A.half*log r ≤ W.energy (fun v => arm (A.profile (p v))) := by
  rw [W.energy_eq, Sites.half, sum_mul]
  refine sum_le_sum fun i _ => ?_
  apply le_trans _ (h.scalar hr hp.injective (fun v => arm (A.profile (p v)) i) i
    (fun _ => le_max_right _ _) ?_ ?_)
  · simp [hp i,A.arm_site]
  · intro v
    simpa [hp i,A.arm_site] using A.arm_le (p v) i
  intro j hij
  simp [hp j,A.arm_site,hij]

theorem Diagonal.energy_outer (h : W.Diagonal) (hr : 0 < r) (hp : W.Placed A p)
    (hu : 0 ≤ u) (hg : A.Gap u) :
    (A.half-3*u)*log r ≤ W.energy (fun v => outer u (A.profile (p v))) := by
  have hsum : A.half-3*u = ∑ i, (A.leg i-u) := by
    simp [Sites.half, sum_sub_distrib]
  rw [W.energy_eq, hsum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have he : outer u (A.profile (p (W.mark i))) i = A.leg i - u := by
    simp [outer,hp i,A.arm_site,max_eq_left (sub_nonneg.mpr (A.gap_leg hg i))]
  apply le_trans _ (h.scalar hr hp.injective (fun v => outer u (A.profile (p v)) i) i
    (fun _ => le_max_right _ _) ?_ ?_)
  · exact le_of_eq (by rw [he])
  · intro v
    exact max_le_max (sub_le_sub_right (A.arm_le (p v) i) _) le_rfl |>.trans
      (by rw [he,max_eq_left (sub_nonneg.mpr (A.gap_leg hg i))])
  intro j hij
  simp [outer,hp j,A.arm_site,hij,max_eq_right (neg_nonpos.mpr hu)]

theorem Diagonal.energy_border (h : W.Diagonal) (hr : 0 < r) (hp : W.Placed A p)
    (hu : 0 ≤ u) (hg : A.Gap u) :
    2*u*minUnitCost K r ≤
      ∑ e, penalty (border u (A.profile (p (W.src e)))) (border u (A.profile (p (W.dst e)))) *
        log (W.dim e) := by
  rcases hu.eq_or_lt with hu|hu
  · subst u
    simp only [mul_zero, zero_mul]
    refine sum_nonneg fun e _ => mul_nonneg ?_ (Real.log_natCast_nonneg _)
    exact add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
  apply h.round hr (fun v => border u (A.profile (p v))) hu
    (fun _ _ => ⟨clamp_nonneg hu.le _,min_le_right _ _⟩)
  intro i j
  rw [hp, A.border_site hu.le hg]

/-- Uniform over the number of auxiliary vertices, the topology,
all bond dimensions and all local maps on the specified field. -/
theorem Diagonal.median_gap (h : W.Diagonal) (hr : 0 < r) (hp : W.Placed A p)
    (hu : 0 ≤ u) (hg : A.Gap u) :
    A.half*log r + u/2*(minUnitCost K r - 3/2*log r) ≤ W.charge p := by
  have he : 2*u*minUnitCost K r + (A.half-3*u)*log r + 3*(A.half*log r) ≤ 4*W.charge p := by
    apply le_trans (add_le_add (add_le_add (h.energy_border hr hp hu hg)
      (h.energy_outer hr hp hu hg)) (mul_le_mul_of_nonneg_left (h.energy_arm hr hp)
        (by norm_num : (0:ℝ) ≤ 3)))
    simp only [energy,charge,Finset.mul_sum,← sum_add_distrib, ← mul_assoc,← add_mul]
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
      (estimate hu (A.admissible hg _) (A.admissible hg _) (A.control _ _))
      (Real.log_natCast_nonneg _)
  linarith

theorem Diagonal.half_perimeter (h : W.Diagonal) (hr : 0 < r) (hp : W.Placed A p) :
    A.half*log r ≤ W.charge p := by
  simpa using h.median_gap hr hp le_rfl A.zero_gap

theorem Diagonal.strict (h : W.Diagonal) (hr : 2 ≤ r) (hp : W.Placed A p)
    (hu : 0 < u) (hg : A.Gap u) : A.half*log r < W.charge p :=
  lt_of_lt_of_le (lt_add_of_pos_right _
    (mul_pos (half_pos hu) (sub_pos.mpr (minUnitCost_strict K hr))))
    (h.median_gap (by omega) hp hu.le hg)

end Web
end QGCT.TensorPricing
