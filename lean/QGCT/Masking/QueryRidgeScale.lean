module

public import QGCT.Masking.QueryRidgeGap

/-!
# A sparse detector in c+1 queries at inverse table-size error

At each fixed positive factor count c, the detector handles the
whole indicated edit sphere. It needs only signed permutation gates
and at most 4N^(c+1) initially occupied basis coordinates.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise Filter
open scoped Classical

namespace Coherent.Dense.Ridge

open Quadratic (Sparse)

variable {n c d m : ℕ} {a z : ℝ} {D : ℕ → ℕ}

def penalty (n d c : ℕ) := (Oscillation.mass n d + 2*d)^(2*(c+1))

theorem leak (ha : 0 < a) (hl : a ≤ Real.sqrt 2) (n d c : ℕ) :
    ((2:ℝ)^n)^c * (amplitude n d (a^n)/2^n)^(2*(c+1)) ≤
      penalty n d c / (2:ℝ)^n := by
  rw [div_pow,← mul_div_assoc]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (amplitude_nonneg n d (pow_nonneg ha.le n)) (amplitude_bound ha.le n d) _)
      (by positivity)) (by positivity)).trans_eq
  rw [base,max_eq_left hl,mul_pow,pow_mul ((Real.sqrt 2)^n),swapped (Real.sqrt 2),
    Real.sq_sqrt (by norm_num),pow_add _ c 1,pow_one,penalty]
  push_cast
  rw [pow_mul ((2:ℝ)^n),swapped ((2:ℝ)^n),pow_succ]
  field_simp
  ring

theorem room (hd : PolynomiallyBounded D) (ha : 1 < a) (c : ℕ) :
    ∀ᶠ n in atTop, penalty n (D n) c + 5 ≤ ⌊a^n⌋₊ := by
  have hp : PolynomiallyBounded (fun n => penalty n (D n) c + 5) := by
    have hh := (Oscillation.poly hd).2
    unfold penalty
    fun_prop
  exact (growth_geometric hp ha).mono fun _ => Nat.le_floor

def SparseDetects (g : BooleanFunction n) (m c : ℕ) :=
  ∃ E : Experiment n (c+1), Sparse E (n*(c+1)+2) (fun _ => 0) ∧
    ∀ f, edits f g = m → 1/(2:ℝ)^n < distance E c g f

theorem detects (hc : 0 < c) (ha : 0 < a) (hl : a ≤ Real.sqrt 2)
    {g : BooleanFunction n} (hg : Oscillation.Good d g) (hd : 2*c ≤ d)
    (hr : 2*c*a^n ≤ 2^n) (hm : penalty n d c + 5 ≤ ⌊a^n⌋₊) :
    SparseDetects g ⌊a^n⌋₊ c := by
  obtain ⟨E,hp,hE⟩ := realize (c+1) (catalogue g c)
  refine ⟨E,hp,fun f hf => ?_⟩
  have hu := uniform (f := f) hc (Nat.succ_pos _) hg hd hr
    (hf ▸ Nat.floor_le (by positivity : 0 ≤ a^n)) hE
  rw [hf] at hu
  have he : (penalty n d c:ℝ)+5 ≤ (⌊a^n⌋₊:ℝ) := by exact_mod_cast hm
  have hh := (hu.trans (add_le_add_right (leak ha hl n d c) _))
  field_simp at hh ⊢
  linarith only [hh,he,Nat.cast_nonneg (α := ℝ) (penalty n d c)]

theorem profile (hc : 0 < c) (ha : 1 < a) (hl : a < Real.sqrt 2)
    (hz : 0 < z) (he : rate a (c-1) * z < 2^c) (hd : PolynomiallyBounded D) :
    ∃ G : Tables, Profile G D c (c+1) a 2 z ∧
      ∀ᶠ n in atTop, SparseDetects (G n) ⌊a^n⌋₊ c := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  rw [Nat.succ_sub_one] at he
  let L := fun n => D n + 2*(c+1+1) + 2*(c+1)
  have hL : PolynomiallyBounded L := by unfold L; fun_prop
  choose G hG hg using fun n => Oscillation.reference n (L n)
  have hp := zero_lt_one.trans ha
  have ht : a < 2 := hl.trans (by rw [Real.sqrt_lt (by norm_num) (by norm_num)];norm_num)
  have hh : ∀ᶠ n in atTop, SparseDetects (G n) ⌊a^n⌋₊ (c+1) := by
    filter_upwards [room hL ha (c+1),radius hp ht (c+1)] with n hn hm
    exact detects (Nat.succ_pos _) hp hl.le (hg n) (Nat.le_add_left ..) hm hn
  refine ⟨G,⟨(Oscillation.poly hL).1.mono_of_le hG,?_,?_,?_⟩,hh⟩
  · filter_upwards [radius hp ht 1] with n hn
    rw [Nat.cast_one,mul_one] at hn
    exact_mod_cast (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ a^n))
      (by norm_num : (0:ℝ) ≤ 2)).trans hn
  · filter_upwards [high_room hL hp ht hz he] with n hn
    intro j hj f hf m hm
    exact hn _ (hg n) j hj f hf m (hm.trans (Nat.le_add_right ..))
  filter_upwards [hh] with n hn
  obtain ⟨E,_,hE⟩ := hn
  exact ⟨E,hE⟩

end Coherent.Dense.Ridge

end QGCT.Masking
