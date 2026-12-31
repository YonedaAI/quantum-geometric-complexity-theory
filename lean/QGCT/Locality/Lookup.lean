module

public import QGCT.Locality.Weighted
public import QGCT.Masking.QueryLeadingPartial
public import Cslib.Foundations.Data.Nat.Asymptotics

/-!
# Charging each lookup table at the Shannon scale
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Locality

variable {n m k : ℕ}

open Filter

theorem full_table : ∀ᶠ b : ℕ in atTop, b * tables b ≤ 2 * 2^b + 24*b^2 := by
  obtain ⟨w₀,hw⟩ := Masking.Coherent.Leading.with_log (u := 1) (by decide)
  filter_upwards [eventually_ge_atTop (w₀+1)] with b hb
  have hh : w₀ ≤ 2^b := (show w₀ ≤ b by omega).trans (Nat.lt_two_pow_self (n := b)).le
  obtain ⟨f,_,he⟩ := exists_mem_eq_sup (univ : Finset (BooleanFunction b)) univ_nonempty size
  obtain ⟨g,hg,hc⟩ := hw (2^b) hh b (by omega) le_rfl b le_rfl univ
    (by rw [card_univ,Moments.rows]) f
  have hgf : g = f := funext fun x => hg x (mem_univ x)
  subst g
  unfold tables
  rw [he]
  change 1*b*size f ≤ (1+1)*2^b + 1*b*(24*b) at hc
  convert hc using 1 <;> ring

def Small (r : ℕ) :=
  ∀ b ≥ r, b * tables b ≤ 2*2^b + 24*b^2 ∧ 45*b^3 ≤ 2^b

theorem eventually_small : ∀ᶠ r : ℕ in atTop, Small r := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (full_table.and
    (Nat.eventually_mul_pow_le_pow 45 3 (show 1 < 2 by decide)))
  filter_upwards [eventually_ge_atTop N] with r hr
  exact fun b hb => hN b (hr.trans hb)

theorem layer_bound {r : ℕ} (h : Small r) (t : ℕ) :
    (r+1) * (layerCost (spanBits r) r t + 4) ≤ 3*2^(r+t+6) := by
  let b := bits r t
  obtain ⟨ht,hp⟩ := h b (by unfold b bits; omega)
  have hr : r+1 ≤ b := by unfold b bits; omega
  have he : spanBits r ≤ 4*b := Nat.mul_le_mul_left _ hr
  unfold layerCost
  change (r+1) * (b * (4 * spanBits r + 1) + tables b + 4) ≤ 3*2^b
  calc
    _ ≤ b * (b * (4*(4*b)+1) + tables b + 4) := by gcongr
    _ ≤ 3 * 2^b := by
      have hl : b ≤ b^2 := by simpa [sq] using Nat.le_mul_self b
      have hm : b^2 ≤ b^3 := Nat.pow_le_pow_right (by omega) (by decide)
      linarith only [ht,hp,hl,hm]

theorem combined {r : ℕ} (h : Small r) (t : ℕ) :
    (r+1)*cost (spanBits r) r t ≤ 3*2^(r+t+6) := by
  induction t with
  | zero =>
    rw [cost,mul_one]
    have := Nat.lt_two_pow_self (n := r+0+6)
    omega
  | succ t ih =>
    rw [cost,show r+(t+1)+6=r+t+6+1 by omega,pow_succ]
    linarith only [ih,layer_bound h t]

end QGCT.Locality
