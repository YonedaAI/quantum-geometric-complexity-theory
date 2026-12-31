module

public import QGCT.Moments.Game
public import QGCT.Gap.LibraryConfinement

/-!
# Multiplicative sampling for rare violations

For an event of probability at most 1/L, relative error 1/k
costs order k²L samples per bit of the row index. The quadratic
exponential remainder is charged only on a positive event.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

open Moments.Game
open Real (exp)
variable {I J : Type*} [Fintype I] {A : I → J → ℝ} {p η : ℝ}

def Binary (A : I → J → ℝ) : Prop := ∀ i j, A i j = 0 ∨ A i j = 1

omit [Fintype I] in
theorem Binary.exp_bound (h : Binary A) (hη : 0 < η) (h₁ : η ≤ 1) (i : I) (j : J) :
    exp (η*A i j) ≤ 1 + (η+η^2)*A i j := by
  rcases h i j with he|he
  · simp [he]
  rw [he,mul_one,mul_one,← add_assoc]
  simpa using exp_quadratic hη h₁ (z := 1) (by simp)

theorem Binary.update (h : Binary A) (hη : 0 < η) (h₁ : η ≤ 1)
    {w : I → ℝ} (hw : ∀ i, 0 < w i) {j : J}
    (hj : ∑ i, w i * A i j ≤ p * ∑ i, w i) :
    ∑ i, w i * exp (η*A i j) ≤ (∑ i, w i) * exp ((η+η^2)*p) := by
  calc
    _ ≤ ∑ i, w i * (1+(η+η^2)*A i j) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h.exp_bound hη h₁ i j) (hw i).le
    _ = (∑ i, w i) + (η+η^2) * ∑ i, w i*A i j := by
      rw [Finset.mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ (∑ i, w i) * ((η+η^2)*p+1) := by
      linarith only [mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ η+η^2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
      (sum_nonneg fun i _ => (hw i).le)

theorem Binary.schedule (h : Binary A) (hη : 0 < η) (h₁ : η ≤ 1)
    (hr : Responds A p) (m : ℕ) :
    ∃ v : Fin m → J, ∑ i, value A v η i ≤ (Fintype.card I:ℝ)*exp (m*((η+η^2)*p)) := by
  induction m with
  | zero => exact ⟨Fin.elim0,by simp [value]⟩
  | succ m ih =>
    obtain ⟨v,hv⟩ := ih
    have hw (i : I) : 0 < value A v η i := Real.exp_pos _
    obtain ⟨j,hj⟩ := hr _ hw
    refine ⟨Fin.cons j v,?_⟩
    have he (i : I) : value A (Fin.cons j v) η i = value A v η i * exp (η*A i j) := by
      simp [value,Fin.sum_univ_succ,mul_add,Real.exp_add,mul_comm]
    simp only [he]
    rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add,← mul_assoc]
    exact (h.update hη h₁ hw hj).trans
      (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le)

theorem Binary.uniform (h : Binary A) (hη : 0 < η) (h₁ : η ≤ 1)
    (hr : Responds A p) (hc : Fintype.card I ≤ 2^d) (hm : (d:ℝ) < N * η^2 * p) :
    ∃ v : Fin N → J, ∀ i : I, ∑ t, A i (v t) < N*((1+2*η)*p) := by
  obtain ⟨v,hv⟩ := h.schedule hη h₁ hr N
  refine ⟨v,fun i => ?_⟩
  have hcard : (Fintype.card I:ℝ) ≤ exp d := by
    have he : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he d
    rw [← Real.exp_natCast_mul,mul_one] at h'
    exact le_trans (by exact_mod_cast hc) h'
  have hstep := (single_le_sum (f := value A v η) (fun _ _ => (Real.exp_pos _).le)
    (mem_univ i)).trans (hv.trans (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le))
  rw [value,← Real.exp_add,Real.exp_le_exp] at hstep
  apply lt_of_mul_lt_mul_left _ hη.le
  linarith only [hstep,hm]

def samples (k L d : ℕ) := (2*k)^2*L*(d+1)

def quota (k d : ℕ) := 4*k*(k+1)*(d+1)

theorem Binary.sample {L : ℕ} (h : Binary A) (hk : 0 < k) (hl : 0 < L)
    (hr : Responds A (1/L)) (hc : Fintype.card I ≤ 2^d) :
    ∃ v : Fin (samples k L d) → J, ∀ i : I, ∑ t, A i (v t) < quota k d := by
  let η := (2*(k:ℝ))⁻¹
  have hη : 0 < η := by unfold η; positivity
  have h₁ : η ≤ 1 := inv_le_one_of_one_le₀ (by
    have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith only [hh])
  have hm : (d:ℝ) < samples k L d * η^2 * (1/(L:ℝ)) := by
    have he : (samples k L d:ℝ) * η^2 * (1/(L:ℝ)) = (d:ℝ)+1 := by
      unfold samples η
      push_cast
      field_simp
    rw [he]; linarith
  have hv : (samples k L d:ℝ)*((1+2*η)*(1/(L:ℝ))) = quota k d := by
    unfold samples quota η
    push_cast
    field_simp
    ring
  simpa only [hv] using h.uniform hη h₁ hr hc hm

end QGCT.Gap.Library
