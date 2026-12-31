module

public import QGCT.Masking.NoiseBalancedMask

/-!
# Three arbitrary-order comparisons and their effective even order

For all lower entries or all samples take the largest even order
within budget. A single tensor of odd order has zero effective even
order. Balanced pairs can agree at every odd order simultaneously.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Filter

namespace Noise

variable {n d k : ℕ} {f g : BooleanFunction n} {ε : ℝ}

def SingleClose (f g : BooleanFunction n) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ xs : Fin d → BitString n, |moment f xs - moment g xs| / 2^n ≤ ε

def effective (d : ℕ) := if Even d then d/2 else 0

theorem SingleClose.even (h : SingleClose f g d ε) (he : 0 ≤ ε) :
    EvenClose f g (effective d) (2*ε) := by
  unfold effective
  split
  · rename_i hd
    have hh (m : ℕ) (hm : m = d) (xs : Fin m → BitString n) :
        |moment f xs - moment g xs| / 2^n ≤ 2*ε := by
      subst m
      exact (h _).trans (by linarith)
    intro xs
    exact hh _ (by obtain ⟨u,hu⟩ := hd;omega) xs
  intro xs
  simp [moment]
  exact he

theorem Agreement.zero (h : Agreement f g d) : TVClose f g d 0 := by
  have hh : EntryClose f g d 0 := by
    intro ℓ hℓ xs
    simp [h _ hℓ]
  intro S hs
  simpa using hh.tvClose S hs

theorem radius_tv (hε : 0 ≤ ε) (h : edits f g ≤ radius n (2*k) ε) :
    TVClose f g (4*k) (ε/2) := by
  intro S hs
  apply (tv_edits f g _ S hs).trans
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^n)]
  have hh := (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h)
      (show 0 ≤ 4 * ((2*k:ℕ):ℝ) by positivity)).trans (radius_lower hε)
  push_cast at hh ⊢
  linarith

variable {T D : ℕ → ℕ} {e : ℕ → ℝ}

def Measures (P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop)
    (T : ℕ → ℕ) (e : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ f g,
    (P n f g → EvenClose f g (T n) (2 * e n)) ∧
    (0 < T n → TVClose f g (4*T n) (e n/2) → P n f g) ∧
    (Agreement f g (2*T n+1) →
      (∀ d, Odd d → ∀ xs : Fin d → BitString n, moment f xs = moment g xs) → P n f g)

theorem Measures.tv (D : ℕ → ℕ) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    Measures (fun n f g => TVClose f g (D n) (e n)) (fun n => D n/2) e := by
  filter_upwards [he] with n hn
  intro f g
  refine ⟨fun h => h.entries _ (by omega),fun ht h S hs => ?_,fun h _ S hs => ?_⟩
  · exact (h S (by omega)).trans (by linarith)
  exact (Agreement.zero h S (by omega)).trans hn

theorem Measures.entries (D : ℕ → ℕ) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    Measures (fun n f g => EntryClose f g (D n) (e n)) (fun n => D n/2) e := by
  filter_upwards [he] with n hn
  intro f g
  refine ⟨fun h xs => (h _ (by omega) xs).trans (by linarith),fun ht h d hd xs => ?_,
    fun h _ d hd xs => ?_⟩
  · exact (h.entries d (by omega) xs).trans (by linarith)
  simpa [h d (by omega)] using hn

theorem Measures.single (D : ℕ → ℕ) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    Measures (fun n f g => SingleClose f g (D n) (e n)) (fun n => effective (D n)) e := by
  filter_upwards [he] with n hn
  intro f g
  refine ⟨fun h => h.even hn,fun ht h xs => ?_,fun h ho xs => ?_⟩
  · have hp : D n ≤ 4 * effective (D n) := by
      by_cases hEven : Even (D n) <;> simp [effective,hEven] at ht ⊢
      omega
    exact (h.entries _ hp xs).trans (by linarith)
  have heq : moment f xs = moment g xs := by
    rcases Nat.even_or_odd (D n) with h₁|h₁
    · exact h _ (by rw [effective,ite_eq_left h₁];omega) xs
    exact ho _ h₁ _
  simpa [heq] using hn

end Noise

end QGCT.Masking
