module

public import QGCT.Masking.NoiseDegreeScale

/-!
# A uniform repair theorem and the fixed-degree threshold

For every prescribed positive degree, both polynomial resource bounds
and uniform unique correction of the top layer have the same threshold.
The criterion permits oscillating orders and arbitrary nonnegative
error allowances when the orders are polynomially bounded.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter

namespace Noise

variable {n r t a : ℕ} {T : ℕ → ℕ} {e : ℕ → ℝ} {ε : ℝ}
  {f g : BooleanFunction n} {P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop}

theorem EvenClose.degree (h : EvenClose f g t (2*ε)) (hg : Low (r+2) g)
    (ht : 2^r ≤ t) (he : ε ≤ 1/4) (ha : ε * 2^n ≤ (t:ℝ) * a)
    (hs : 2^r * (2 * (4 * 2^r * a)) < 2^n) :
    ∃! p, Low (r+1) p ∧ edits f (combine g p) ≤ 4 * 2^r * a := by
  have hb : 0 < 2^r := by positivity
  let k := t / 2^r
  have hk : 0 < k := Nat.div_pos ht hb
  have hu : t ≤ 2 * (2^r*k) := by
    have hh := Nat.mod_add_div t (2^r)
    have hm := Nat.mod_lt t hb
    have hl := Nat.mul_le_mul_left (2^r) hk
    unfold k at *
    omega
  apply (h.truncate (Nat.mul_div_le t (2^r))).unique hg hk (by linarith) _ hs
  calc
    _ = 2 * (ε * 2^n) := by ring
    _ ≤ 2 * ((t:ℝ) * a) := by gcongr
    _ ≤ 2 * (((2 * (2^r*k):ℕ):ℝ) * a) := by gcongr
    _ = (k:ℝ) * (↑(4 * 2^r * a : ℕ) : ℝ) := by push_cast;ring

def DegreeRepair (r : ℕ) (P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop) : Prop :=
  ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ᶠ n in atTop, ∀ f g, Low (r+2) g → P n f g →
    ∃! u, Low (r+1) u ∧ edits f (combine g u) ≤ p n

theorem DegreeRepair.size (h : DegreeRepair r P) : DegreeSize r P := by
  obtain ⟨p,hp,hh⟩ := h
  intro F G hfg
  have hb : PolynomiallyBounded (fun n => 6 * (n+1)^(r+1) + p n * (2*n+2) + 5) := by fun_prop
  apply hb.mono
  filter_upwards [hh,hfg] with n hn hf
  obtain ⟨u,⟨hu,he⟩,_⟩ := hn (F n) (G n) hf.1 hf.2
  have hs := (hf.1.add hu.mono).size
  apply (edits_cost _ (combine (G n) u)).trans
  exact Nat.add_le_add_right (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ he)) _

theorem Measures.repair (hp : Measures P T e) (he : Admissible e) (h : DegreeScale r T e) :
    DegreeRepair r P := by
  obtain ⟨p,hp',hh⟩ := h.2
  have hb : PolynomiallyBounded (fun n => 2^r * (2 * (4 * 2^r * p n))) := by fun_prop
  obtain ⟨j,hj⟩ := hb
  refine ⟨fun n => 4 * 2^r * p n,by fun_prop,?_⟩
  filter_upwards [hp,he,h.1,hh,hj,power_domination j] with n hn hε ht hc hm hl
  intro f g hg hfg
  exact ((hn _ _).1 hfg).degree hg ht (by linarith [hε.2]) hc (hm.trans_lt hl)

theorem Measures.transfer_iff (hp : Measures P T e)
    (he : Admissible e ∨ (PolynomiallyBounded T ∧ ∀ᶠ n in atTop, 0 ≤ e n)) (r : ℕ) :
    (DegreeRepair r P ↔ DegreeScale r T e) ∧
    (DegreeSize r P ↔ DegreeScale r T e) ∧
    (DegreePrice r P ↔ DegreeScale r T e) := by
  have hn : DegreePrice r P → DegreeScale r T e := by
    rcases he with h|⟨ht,h₀⟩
    · exact hp.necessary_scale h
    exact hp.necessary_poly ht h₀
  have hs : DegreeScale r T e → DegreeRepair r P := by
    intro h
    apply hp.repair _ h
    exact he.elim id (fun hu => h.2.admissible hu.1 hu.2)
  exact ⟨⟨fun h => hn h.size.price,hs⟩,
    ⟨fun h => hn h.price,fun h => (hs h).size⟩,⟨hn,fun h => (hs h).size.price⟩⟩

end Noise

end QGCT.Masking
