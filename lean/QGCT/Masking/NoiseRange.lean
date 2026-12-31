module

public import QGCT.Masking.NoiseUnit

/-!
# Uniform correction at all orders under positive overlap or unit entry error

At low normalized error use repeated derivative tests. At larger
error positive overlap or a nonnegative sign sum is enough. The
latter argument loses a factor proportional to the input width,
which is harmless for the polynomial criterion.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Filter QGCT.Moments

namespace Noise

variable {n r t a : ℕ} {T : ℕ → ℕ} {e : ℕ → ℝ} {ε : ℝ}
  {f g : BooleanFunction n} {P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop}

def Survives (f g : BooleanFunction n) (t : ℕ) : Prop :=
  Common f g (2*t) ∨ EvenClose f g t 1

theorem Survives.rare (h : Survives f g t) (hc : EvenClose f g t (2*ε))
    (hg : Low (r+2) g) (ht : 2^r ≤ t) (ha : ε * 2^n ≤ (t:ℝ) * a) :
    Rare (16 * (n+1) * 2^r * a) (r+1) (combine f g) := by
  have hb : 0 < 2^r := by positivity
  let k := t / 2^r
  have hk : 0 < k := Nat.div_pos ht hb
  have hl : 2^r*k ≤ t := Nat.mul_div_le _ _
  have hu : t ≤ 2 * (2^r*k) := by
    have hh := Nat.mod_add_div t (2^r)
    have hm := Nat.mod_lt t hb
    have hx := Nat.mul_le_mul_left (2^r) hk
    unfold k at *
    omega
  by_cases he : ε ≤ 1/4
  · apply (hc.truncate hl).rare hg hk (by linarith)
    rw [mul_assoc 2]
    apply le_trans (mul_le_mul_of_nonneg_left ha (show (0:ℝ) ≤ 2 by norm_num))
    have hh : 2 * (t*a) ≤ k * (16 * (n+1) * 2^r * a) := by
      have hm : 4 ≤ 16 * (n+1) := by omega
      calc
        _ ≤ 2 * ((2 * (2^r*k)) * a) := by gcongr
        _ = k * (4 * 2^r * a) := by ring
        _ ≤ _ := by gcongr
    exact_mod_cast hh
  have hn : 2^n ≤ 4 * (t*a) := by
    have hh : (2:ℝ)^n ≤ 4 * ((t:ℝ)*a) := by
      linarith only [ha,mul_le_mul_of_nonneg_right (lt_of_not_ge he).le
        (show (0:ℝ) ≤ 2^n by positivity)]
    exact_mod_cast hh
  have hq : 2 * (n+1) * 2^n ≤ k * (16 * (n+1) * 2^r * a) := by
    apply (Nat.mul_le_mul_left _ hn).trans
    calc
      _ ≤ 2 * (n+1) * (4 * ((2 * (2^r*k)) * a)) := by gcongr
      _ = _ := by ring
  rcases h with ho|he'
  · have hh : 2^(r+1)*k ≤ 2*t := by
      rw [pow_succ']
      exact (le_of_eq (Nat.mul_assoc _ _ _)).trans (Nat.mul_le_mul_left _ hl)
    exact UnitBound.rare (Or.inl (fun d hd => ho d (hd.trans hh))) hg hk hq
  exact (he'.truncate hl).unit_rare hg hk hq

def InRange (P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop)
    (T : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ f g, P n f g → Survives f g (T n)

theorem Measures.repair_range (hp : Measures P T e) (hu : InRange P T) (h : DegreeScale r T e) :
    DegreeRepair r P := by
  obtain ⟨p,hp',hh⟩ := h.2
  let q (n : ℕ) := 16 * (n+1) * 2^r * p n
  have hq : PolynomiallyBounded q := by unfold q;fun_prop
  have hb : PolynomiallyBounded (fun n => 2^r * (2 * q n)) := by fun_prop
  obtain ⟨j,hj⟩ := hb
  refine ⟨q,hq,?_⟩
  filter_upwards [hp,hu,h.1,hh,hj,power_domination j] with n hn hf ht hc hm hl
  intro f g hg hfg
  exact ((hf _ _ hfg).rare ((hn _ _).1 hfg) hg ht hc).unique (hm.trans_lt hl)

theorem Measures.scale_unit (hp : Measures P T e)
    (he : ∀ᶠ n in atTop, 0 ≤ e n ∧ e n ≤ 1) (h : DegreePrice r P) : DegreeScale r T e := by
  let b := fun n => min (e n) (1/8)
  have hb : Admissible b := he.mono fun _ h₀ => ⟨le_min h₀.1 (by norm_num),min_le_right _ _⟩
  obtain ⟨p,hp',hh⟩ := hp.precision_minor h hb (Eventually.of_forall fun _ => min_le_left _ _)
  refine ⟨hp.order h,fun n => 8 * p n,by fun_prop,?_⟩
  filter_upwards [he,hh] with n hn hl
  have hx : e n ≤ 8 * b n := by
    unfold b
    rcases min_choice (e n) (1/8) with hx|hx <;> rw [hx] <;> linarith [hn.1,hn.2]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hx (by positivity : (0:ℝ) ≤ 2^n)]

theorem Measures.unit_iff (hp : Measures P T e) (hu : InRange P T)
    (he : ∀ᶠ n in atTop, 0 ≤ e n ∧ e n ≤ 1) (r : ℕ) :
    Classification (r+1) P (DegreeScale r T e) := by
  have hn : DegreePrice r P → DegreeScale r T e := hp.scale_unit he
  have hs : DegreeScale r T e → DegreeRepair r P := hp.repair_range hu
  exact ⟨⟨fun h => hn (DegreeRepair.size h).price,hs⟩,
    ⟨fun h => hn (DegreeSize.price h),fun h => (hs h).size⟩,
    ⟨hn,fun h => (hs h).size.price⟩⟩

end Noise

end QGCT.Masking
