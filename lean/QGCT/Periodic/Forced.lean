module

public import QGCT.Periodic.Spectrum
public import QGCT.Periodic.Character

/-!
# Necessary return times from partial traces

For arbitrary observed degrees the rational character factors through
the gcd with the exponent. For initial segments we get an exact criterion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Matrix Finset

variable {W : Type*} [Fintype W] [DecidableEq W] {n d L : ℕ}
  {U : Matrix W W ℂ}

theorem coprime_trace {h : ℕ} {c : ℚ} (hn : n ≠ 0)
    (hu : U ^ n = 1) (hh : Nat.Coprime h n) (hc : U.trace = c) :
    (U ^ h).trace = c := by
  obtain ⟨z,hz,ht⟩ := spectrum hn hu
  rw [ht]
  apply coprime_sum hn hz hh
  simpa [hc] using (ht 1).symm

theorem gcd_trace {c : ℚ} (hn : n ≠ 0) (hu : U ^ n = 1) (hc : (U ^ d).trace = c) :
    (U ^ d.gcd n).trace = c := by
  let g := d.gcd n
  have hg : 0 < g := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero hn)
  have hd : g ∣ d := Nat.gcd_dvd_left _ _
  have hd' : g ∣ n := Nat.gcd_dvd_right _ _
  have hr : 0 < n/g := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd') hg
  let : NeZero (n/g) := ⟨hr.ne'⟩
  let u : (ZMod (n/g))ˣ := ZMod.unitOfCoprime (d/g) (Nat.coprime_div_gcd_div_gcd hg)
  let j := (u⁻¹ : (ZMod (n/g))ˣ).val.val
  have hi : (d/g) * j ≡ 1 [MOD (n/g)] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul,Nat.cast_one]
    unfold j
    rw [ZMod.natCast_zmod_val]
    exact u.val_inv
  have hr' : (U ^ g) ^ (n/g) = 1 := by rw [← pow_mul,Nat.mul_div_cancel' hd',hu]
  have hret : (U ^ d) ^ (n/g) = 1 := by
    rw [← Nat.mul_div_cancel' hd,pow_mul,← pow_mul,Nat.mul_comm (d/g),pow_mul,hr',one_pow]
  have h := coprime_trace hr.ne' hret (ZMod.val_coe_unit_coprime u⁻¹) hc
  have hb : (U ^ d) ^ j = U ^ g := by
    have ht := pow_eq_pow_of_modEq hi hr'
    rw [pow_one,pow_mul,← pow_mul U g,Nat.mul_div_cancel' hd] at ht
    exact ht
  rw [← hb]
  exact h

theorem dimension (hn : n ≠ 0) (hu : U ^ n = 1) (d : ℕ) :
    ‖(U ^ d).trace‖ ≤ Fintype.card W := by
  obtain ⟨z,hz,ht⟩ := spectrum hn hu
  rw [ht]
  refine (norm_sum_le _ _).trans ?_
  have h (i : W) : ‖z i‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (hz i) hn
  simp [norm_pow,h]

theorem forced {v : ℕ → ℚ} (hv : ∀ a b, 0 < a → a < b → b ≤ L → v a ≠ v b)
    (hn : n ≠ 0) (hu : U ^ n = 1)
    (ht : ∀ j, 0 < j → j ≤ L → (U ^ j).trace = (v j : ℂ)) : period L ∣ n := by
  apply Finset.lcm_dvd
  intro i hi
  have hd : i+1 ≤ L := mem_range.mp hi
  have hp : 0 < (i+1).gcd n := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  have hle := Nat.gcd_le_left n (Nat.succ_pos i)
  apply Nat.gcd_eq_left_iff_dvd.mp
  refine hle.eq_or_lt.resolve_right fun hlt => ?_
  have he := gcd_trace hn hu (ht _ (Nat.succ_pos _) hd)
  rw [ht _ hp (hle.trans hd)] at he
  exact hv _ _ hp hlt hd (Rat.cast_injective he)

end QGCT.Periodic
