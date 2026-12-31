module

public import QGCT.Spans.Whole

/-!
# Choosing the cutoff that balances the two payment estimates
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

variable {s : ℝ}

theorem dyadic (hs : 1 ≤ s) (hx : s ≤ 2^k) :
    ∃ m : ℕ, 2^m * s ≤ 2^k ∧ 2^k ≤ 2*2^m*s := by
  have he : ∃ m : ℕ, (2:ℝ)^k < 2^m * s := by
    refine ⟨k+1,lt_of_lt_of_le ?_ (le_mul_of_one_le_right (by positivity) hs)⟩
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (by positivity) (by norm_num)
  obtain ⟨m,hm⟩ : ∃ m, Nat.find he = m+1 := by
    have hp : Nat.find he ≠ 0 := by
      intro h
      have hh := Nat.find_spec he
      rw [h,pow_zero,one_mul] at hh
      exact not_lt.mpr hx hh
    exact Nat.exists_eq_succ_of_ne_zero hp
  have hh := Nat.find_spec he
  rw [hm,pow_succ'] at hh
  exact ⟨m,le_of_not_gt (Nat.find_min he (by omega)),hh.le⟩

theorem doubled_power (k : ℕ) : (4:ℝ)^k = 2^k * 2^k := by rw [← mul_pow]; norm_num

theorem balance_bound (hs : 1 ≤ s) (he : s^2 = (d:ℝ)*k) (hx : s ≤ 2^k) :
    ∃ m, sparseBound k m d ≤ 5131 * (2^k * s) := by
  obtain ⟨m,hl,hu⟩ := dyadic hs hx
  have hp : 0 ≤ s := by linarith
  have hn : 1 ≤ (2:ℝ)^k * s := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hs
  have h₁ : 5120*d*(k:ℝ)*2^m ≤ 5120*(2^k*s) := by
    have h := mul_le_mul_of_nonneg_right hl hp
    rw [mul_assoc,← sq,he] at h
    linarith only [h]
  have h₂ : (4:ℝ)^k * 4 / 2^m ≤ 8 * (2^k*s) := by
    rw [doubled_power,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 2^k)]
  refine ⟨m,?_⟩
  unfold sparseBound
  linarith only [h₁,h₂,hn]

theorem tiny_span (p : Model n I) (hk : ∀ i, (p.row i).points.card ≤ k) :
    CheapMean p (1 + (4:ℝ)^k * 4) := by
  intro S hs
  have he : Linear (groundCode n) := Set.singleton_subset_iff.mpr (linear n).zero
  have hh (i : I) : average (p.row i) S ≤
      spent (p.row i) S (groundCode n) + 4^k * bill (p.row i) S := by
    have hm := omission (p.row i) hs (hk i) he
    have hx : 1 ≤ (count (groundCode n) (p.row i).points:ℝ) := by
      exact_mod_cast positive _ _
    have hu := (le_mul_of_one_le_left (le_max_left _ _) hx).trans hm
    exact sub_le_iff_le_add'.mp ((le_max_right _ _).trans hu)
  have hc : base (groundCode n) ∪ S ⊆ insert (fun _ => false) S := by
    rintro _ ((ha|ha)|ha)
    · exact Set.mem_insert_of_mem _ (hs ha)
    · exact Set.mem_insert_iff.mpr (Or.inl ha)
    exact Set.mem_insert_of_mem _ ha
  have hu : ∑ i, spent (p.row i) S (groundCode n) ≤ 1 := by
    simp only [spent,sum_sub_distrib,sub_le_iff_le_add']
    exact ((p.fee univ).mono hc).trans
      ((p.fee univ).step _ (.const false) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j))
  refine (sum_le_sum (s := univ) fun i _ => hh i).trans ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add hu (mul_le_mul_of_nonneg_left (bill_le p hs) (by positivity))

end QGCT.Spans
