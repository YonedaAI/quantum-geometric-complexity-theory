module

public import QGCT.Masking.QueryCyclePolicy

/-!
# Adaptive and fixed-sample variation versus powered moments

Any full output law controls its parity expectation. Conversely,
Walsh inversion bounds a single path discrepancy by the largest
subtuple discrepancy, even when the addresses vary by path.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Rigidity
open scoped Classical

namespace Coherent.Cycles

variable {n c d : ℕ} {f g : BooleanFunction n} {b ε : ℝ}

theorem moment_tv (f g : BooleanFunction n) (c : ℕ) (xs : Fin d → BitString n) :
    |moment f xs ^ c - moment g xs ^ c| / (2^n)^c ≤
      2*(Policy.fixed xs).tv f g c := by
  rw [← full_moment,← full_moment,← walsh_forward,← walsh_forward,← sum_sub_distrib]
  have he : 2*(Policy.fixed xs).tv f g c =
      (∑ y, |hits f c xs y - hits g c xs y|) / (2^n)^c := by
    unfold Policy.tv Policy.fixed Policy.count
    field_simp
  rw [he]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (abs_sum_le_sum_abs ..).trans
  exact sum_le_sum fun _ _ => by rw [← sub_mul,abs_mul,abs_chi,mul_one]

theorem Policy.tv_close (P : Policy n d)
    (h : ∀ m ≤ d, ∀ xs : Fin m → BitString n, |moment f xs ^ c - moment g xs ^ c| / (2^n)^c ≤ ε) :
    P.tv f g c ≤ 2^d * ε / 2 := by
  have hh (m) (hm : m ≤ d) : Close f g c m (ε * (2^n)^c) :=
    fun xs => (div_le_iff₀ (by positivity : 0 < ((2:ℝ)^n)^c)).mp (h m hm xs)
  rw [Policy.tv,div_le_iff₀ (by positivity)]
  apply (sum_le_sum fun y _ => hit_bound hh (P.addr y) y).trans
  rw [sum_const,card_univ,rows,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem Policy.tv_zero (P : Policy n d)
    (h : ∀ m ≤ d, ∀ xs : Fin m → BitString n, moment f xs ^ c = moment g xs ^ c) :
    P.tv f g c = 0 := by
  have hh := P.tv_close (c := c) (f := f) (g := g) (ε := 0)
    (fun m hm xs => by rw [h m hm xs,sub_self,abs_zero,zero_div])
  rw [mul_zero,zero_div] at hh
  exact le_antisymm hh (by unfold Policy.tv; positivity)

def Fixed (f g : BooleanFunction n) (c d : ℕ) (ε : ℝ) :=
  ∀ m ≤ d, ∀ xs : Fin m → BitString n, (Policy.fixed xs).tv f g c ≤ ε

def Adaptive (f g : BooleanFunction n) (c d : ℕ) (ε : ℝ) :=
  ∀ m ≤ d, ∀ P : Policy n m, P.tv f g c ≤ ε

theorem Adaptive.fixed (h : Adaptive f g c d ε) : Fixed f g c d ε :=
  fun _ hm xs => h _ hm (Policy.fixed xs)

theorem Fixed.close (h : Fixed f g c d ε) :
    ∀ m ≤ d, Close f g c m (2*ε*(2^n)^c) := by
  intro m hm xs
  exact (div_le_iff₀ (by positivity)).mp ((moment_tv f g c xs).trans (by gcongr;exact h m hm xs))

theorem adaptive_iff (f g : BooleanFunction n) (c d : ℕ) :
    Adaptive f g c d 0 ↔ ∀ m ≤ d, ∀ xs : Fin m → BitString n, moment f xs ^ c = moment g xs ^ c := by
  constructor
  · intro h m hm xs
    have hh := h.fixed.close m hm xs
    rw [mul_zero,zero_mul] at hh
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
  exact fun h m hm P => (P.tv_zero (fun i hi => h i (hi.trans hm))).le

theorem fixed_iff (f g : BooleanFunction n) (c d : ℕ) :
    Fixed f g c d 0 ↔ Adaptive f g c d 0 := by
  refine ⟨fun h => (adaptive_iff ..).mpr ?_,Adaptive.fixed⟩
  intro m hm xs
  have hh := h.close m hm xs
  rw [mul_zero,zero_mul] at hh
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)

end Coherent.Cycles

end QGCT.Masking
