module

public import QGCT.Masking.LayerThreshold

/-!
# Uniform recovery of the highest degree part for variable degrees

Recovering the top part needs no fixed bound on the degree. If the
measurement order is polynomial, it suffices to meet the pointwise
order and precision requirements. Recovering polynomial cost requires
the additional degree condition below fixed sublinear powers.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise QGCT.Moments QGCT.Voting Filter

namespace Layers

variable {R T D : ℕ → ℕ} {e : ℕ → ℝ}
    {P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop}

def Recovery (R : ℕ → ℕ) (P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop) : Prop :=
  ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ᶠ n in atTop, ∀ f g, Low (R n+1) g → P n f g →
    ∃! u, Low (R n) u ∧ edits f (combine g u) ≤ p n

theorem recovery (hr : ∀ᶠ n in atTop, 0 < R n)
    (hp : Measures P T e) (ht : PolynomiallyBounded T)
    (ho : ∀ᶠ n in atTop, 2^(R n) ≤ 2*T n) (hc : Precision T e) : Recovery R P := by
  obtain ⟨p,hu,hh⟩ := hc
  have hb : PolynomiallyBounded (fun n => 2^(R n-1)) := by
    apply ht.mono
    filter_upwards [hr,ho] with n hn hs
    obtain ⟨r,hr'⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hr',pow_succ] at hs
    rw [hr',Nat.succ_sub_one]
    omega
  have hg : PolynomiallyBounded (fun n => 2^(R n-1)*(2*(4*2^(R n-1)*p n))) := by fun_prop
  obtain ⟨j,hj⟩ := hg
  have ha := Precision.small (T := T) (e := e) ⟨p,hu,hh⟩ ht
  refine ⟨fun n => 4*2^(R n-1)*p n,by fun_prop,?_⟩
  filter_upwards [hr,hp,ho,hh,hj,power_domination j,ha] with n hn hs hu hv hw hl he'
  obtain ⟨r,hr'⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hr',pow_succ] at hu
  rw [hr',Nat.succ_sub_one] at hw ⊢
  intro f g hg hfg
  exact ((hs _ _).1 hfg).degree hg (by omega) (by linarith) hv (hw.trans_lt hl)

def Unconditional (R : ℕ → ℕ) (P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop)
    (cost : {n : ℕ} → BooleanFunction n → ℕ) : Prop :=
  ∀ F G : Tables, (∀ᶠ n in atTop, Low (R n+1) (G n) ∧ P n (F n) (G n)) →
    PolynomiallyBounded (fun n => cost (F n))

theorem Recovery.size (h : Recovery R P) (hb : Bounded R) : Unconditional R P size := by
  obtain ⟨p,hp,hh⟩ := h
  obtain ⟨s,hs⟩ := hb
  intro F G hf
  have hu : PolynomiallyBounded (fun n => 6*(n+1)^s+p n*(2*n+2)+5) := by fun_prop
  apply hu.mono
  filter_upwards [hs,hh,hf] with n hn ht hg
  obtain ⟨u,⟨hl,he⟩,_⟩ := ht _ _ hg.1 hg.2
  have hu := ((hg.1.add hl.mono).weaken (Nat.succ_le_succ hn)).size
  exact (edits_cost _ _).trans (Nat.add_le_add_right
    (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ he)) _)

def Criterion (R : ℕ → ℕ) (P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop)
    (A : Prop) : Prop :=
  (Retains R P size ↔ A) ∧ (Retains R P batchSize ↔ A) ∧
  (Unconditional R P size ↔ A) ∧ (Unconditional R P batchSize ↔ A) ∧ (Weak R P ↔ A)

theorem criterion (hr : ∀ᶠ n in atTop, 0 < R n)
    (hd : PowerOrder D) (ha : Absorbs P D) (hp : Measures P T e)
    (ht : PolynomiallyBounded T) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    Criterion R P (Threshold R T e) := by
  have lo : Weak R P → Threshold R T e := fun h => h.necessary hr hd ha hp ht he
  have up : Threshold R T e → Unconditional R P size :=
    fun h => (recovery hr hp ht h.2.1 h.2.2).size h.1
  have up' : Threshold R T e → Unconditional R P batchSize :=
    fun h F G hfg => batch_poly_of_size (up h F G hfg)
  exact ⟨⟨fun h => lo (weak_size h),fun h F G hfg _ => up h F G hfg⟩,
    ⟨fun h => lo (weak_price h),fun h F G hfg _ => up' h F G hfg⟩,
    ⟨fun h => lo (fun F G hfg _ => batch_poly_of_size (h F G hfg)),up⟩,
    ⟨fun h => lo (fun F G hfg _ => h F G hfg),up'⟩,
    ⟨lo,fun h F G hfg _ => up' h F G hfg⟩⟩

end Layers

end QGCT.Masking
