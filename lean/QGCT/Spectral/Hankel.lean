module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Gram forms from scalar moments

No isolation, lower bound on the spectral weights or convergence rate is needed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter
open scoped Classical Topology

namespace QGCT.Spectral

def moment (p a : ℕ → ℝ) (n : ℕ) := ∑' j, p j * a j ^ n

def hankel (p a : ℕ → ℝ) (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  .of fun r c => moment p a (r.val + c.val)

structure Data (p a : ℕ → ℝ) : Prop where
  pos : ∀ j, 0 ≤ p j
  finite : Summable p
  lower : ∀ j, 0 ≤ a j
  upper : ∀ j, a j ≤ 1

def ev {d : ℕ} (v : Fin d → ℝ) (z : ℝ) := ∑ l, z ^ l.val * v l

variable {p a : ℕ → ℝ} {d : ℕ}

theorem Data.has (h : Data p a) (n : ℕ) :
    HasSum (fun j => p j * a j ^ n) (moment p a n) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun j => mul_nonneg (h.pos j) (pow_nonneg (h.lower j) _))
    (fun j => mul_le_of_le_one_right (h.pos j)
      (pow_le_one₀ (h.lower j) (h.upper j))) h.finite

theorem Data.row (h : Data p a) (v : Fin d → ℝ) (r : Fin d) :
    HasSum (fun j => p j * a j ^ r.val * ev v (a j)) ((hankel p a d *ᵥ v) r) := by
  have hs := hasSum_sum (s := univ) (fun c (_ : c ∈ (univ : Finset (Fin d))) =>
    (h.has (r.val+c.val)).mul_right (v c))
  refine hs.congr_fun (fun j => ?_)
  simp only [ev,Finset.mul_sum,pow_add,mul_assoc]

theorem Data.form (h : Data p a) (v : Fin d → ℝ) :
    HasSum (fun j => p j * (ev v (a j))^2) (star v ⬝ᵥ hankel p a d *ᵥ v) := by
  have hs := hasSum_sum (s := univ) (fun r (_ : r ∈ (univ : Finset (Fin d))) =>
    (h.row v r).mul_left (star v r))
  refine hs.congr_fun (fun j => ?_)
  rw [sq,← mul_assoc,ev,mul_sum]
  exact Finset.sum_congr rfl fun r _ => by simp only [Pi.star_apply,star_trivial]; ring

theorem hitting {z : Fin d → ℝ} (hz : Function.Injective z) {v : Fin d → ℝ} (hv : v ≠ 0) :
    ∃ r, ev v (z r) ≠ 0 := by
  by_contra! h
  apply (det_vandermonde_ne_zero_iff.mpr hz)
  apply exists_mulVec_eq_zero_iff.mp
  exact ⟨v,hv,funext fun r => by simpa [mulVec,dotProduct,ev,vandermonde_apply] using h r⟩

theorem Data.positive (h : Data p a) {z : Fin d → ℝ} (hz : Function.Injective z)
    (hp : ∀ r, ∃ j, a j = z r ∧ 0 < p j) : (hankel p a d).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · exact IsHermitian.ext fun r c => by simp [hankel,Nat.add_comm]
  intro v hv
  obtain ⟨r,hr⟩ := hitting hz hv
  obtain ⟨j,hj,hpj⟩ := hp r
  rw [← (h.form v).tsum_eq]
  apply (h.form v).summable.tsum_pos (fun l => mul_nonneg (h.pos _) (sq_nonneg _)) j
  rw [hj]
  exact mul_pos hpj (sq_pos_of_ne_zero hr)

theorem Data.singular (h : Data p a) {z : Fin d → ℝ} (hz : ¬Function.Injective z)
    (hp : ∀ j, p j ≠ 0 → ∃ r, z r = a j) : (hankel p a d).det = 0 := by
  have hd : (vandermonde z).det = 0 := not_ne_iff.mp (mt det_vandermonde_ne_zero_iff.mp hz)
  obtain ⟨v,hv,he⟩ := exists_mulVec_eq_zero_iff.mpr hd
  apply exists_mulVec_eq_zero_iff.mp
  refine ⟨v,hv,funext fun r => ?_⟩
  rw [← (h.row v r).tsum_eq]
  change _ = (0 : ℝ)
  rw [← tsum_zero (β := ℕ) (α := ℝ)]
  apply tsum_congr
  intro j
  by_cases hj : p j = 0
  · simp [hj]
  obtain ⟨c,hc⟩ := hp j hj
  have hh : ev v (a j) = 0 := by
    rw [← hc]
    simpa [mulVec,dotProduct,ev,vandermonde_apply] using congrFun he c
  simp [hh]

end QGCT.Spectral
