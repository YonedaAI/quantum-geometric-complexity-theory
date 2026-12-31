module

public import QGCT.Ensemble.Iterate

/-!
# A uniform approximation theorem for operations at one setting
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset Real
open QGCT.Torsion QGCT.Control

namespace QGCT.Ensemble

open scoped Matrix.Norms.L2Operator
open Filter Topology CStarRing

variable {I : Type*} {t : I → ℝ} {i j : I} {f g : I → Spin}
variable {r a b : ℝ}
variable {A B : Spin}

def Uniform (t : I → ℝ) (f : I → Spin) :=
  ∀ ε : ℝ, 0 < ε → ∃ g ∈ words t, ∀ i, ‖g i - f i‖ < ε

def Sparse (t : I → ℝ) :=
  ∀ r : ℝ, 0 < r → ∃ K : Finset I, ∀ i, r ≤ |t i| → ∃ j ∈ K, t i = t j

theorem Uniform.mem (h : Uniform t f) : f ∈ bank t := by
  choose u hu he using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
  suffices h : Tendsto u atTop (𝓝 f) from
    (closed_bank t).mem_of_tendsto h (Eventually.of_forall (fun n => word_mem (hu n)))
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_eq_norm]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (he n i).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem Uniform.mul (ht : ∀ i, |t i| < 1) (hf : Uniform t f) (hg : Uniform t g) :
    Uniform t (f*g) := by
  intro ε hε
  obtain ⟨x,hx,hx'⟩ := hf _ (half_pos hε)
  obtain ⟨y,hy,hy'⟩ := hg _ (half_pos hε)
  refine ⟨x*y,(words t).mul_mem hx hy,?_⟩
  intro i
  refine (multiplication (unitary_bank ht (word_mem hx) i)
    (unitary_bank ht hg.mem i) (y i) (f i)).trans_lt ?_
  linarith [hx' i,hy' i]

theorem uniform_word (hf : f ∈ words t) : Uniform t f := by
  intro ε hε
  exact ⟨f,hf,fun i => by simpa⟩

theorem Can.matching (hc : Can t r a f) (K : Finset I) (hb : 0 < b) :
    ∃ g ∈ NearWords t r a, ∀ i ∈ K, ‖g i - f i‖ < b := by
  let U (i : I) := {g : I → Spin | ‖g i - f i‖ < b}
  have ho : IsOpen (⋂ i ∈ K, U i) := isOpen_biInter_finset
    fun i _ => isOpen_lt ((continuous_apply i).sub continuous_const).norm continuous_const
  have hf : f ∈ ⋂ i ∈ K, U i := by simp [U,hb]
  obtain ⟨g,hg,he⟩ := mem_closure_iff.mp hc _ ho hf
  exact ⟨g,he,by simpa only [U,Set.mem_iInter,Set.mem_ofPred_eq] using hg⟩

theorem uniform_spike (ht : ∀ i, |t i| < 1) (hp : ∀ i, 0 ≤ t i)
    (hs : Sparse t) (hi : t i ≠ 0) (ha : Special A) : Uniform t (spike t i A) := by
  obtain ⟨r,hr,h⟩ := focus ht hp hi
  intro ε hε
  obtain ⟨K,hk⟩ := hs _ (lt_min hr (abs_pos.mpr hi))
  obtain ⟨g,hg,he⟩ := (h _ (half_pos hε) A ha).matching K hε
  refine ⟨g,hg.1,?_⟩
  intro j
  rcases lt_or_ge |t j| (min r |t i|) with hj|hj
  · have hn : t j ≠ t i := fun h => (lt_min_iff.mp hj).2.ne (congrArg abs h)
    rw [show spike t i A j = 1 by simp [spike,hn]]
    exact (hg.2 j (lt_min_iff.mp hj).1).trans_lt (half_lt_self hε)
  obtain ⟨k,hk,heq⟩ := hk j hj
  rw [together (word_mem hg.1) heq,show spike t i A j = spike t i A k by simp [spike,heq]]
  exact he k hk

end QGCT.Ensemble
