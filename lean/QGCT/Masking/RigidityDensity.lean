module

public import QGCT.Masking.RigidityPlainLift
public import QGCT.Transfer.Phase

/-!
# Necessary arithmetic conditions at a fixed acceptance count

If the sign tensors agree through order `d` but there is no translation,
the acceptance count is a multiple of `2^(d-1)`. Both acceptance and
rejection counts must be at least `(d+1)*2^(d-1)`. The first condition
uses the exact integral divisibility of the constant coefficient.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

variable {n d L t : ℕ} {f g : BooleanFunction n}

/-- Both divisibility and distance from the two constant functions. -/
def CountRange (n d t : ℕ) : Prop :=
  2^(d-1) ∣ t ∧ (d+1)*2^(d-1) ≤ min t (2^n-t)

theorem sign_sum_count {X : Type*} [Fintype X] (f : X → Bool) :
    ∑ x, zs (f x) = (Fintype.card X : ℤ) - 2 * Phase.count f := by
  have he (x : X) : zs (f x) = 1 - 2*(if f x then 1 else 0) := by
    cases f x <;> decide
  simp only [he,sum_sub_distrib, ← mul_sum,sum_boole,sum_const,card_univ,
    nsmul_eq_mul,mul_one,Phase.count,Quantum.accepting]

theorem sign_sum (f : BooleanFunction n) :
    ∑ x, zs (f x) = (2 : ℤ)^n - 2 * Phase.count f := by
  simpa [BitString] using sign_sum_count f

theorem Agreement.count_eq (h : Agreement f g d) (hd : 1 ≤ d) : Phase.count f = Phase.count g := by
  have he : zmoment f (fun _ : Fin 1 => fun _ => false) =
      zmoment g (fun _ : Fin 1 => fun _ => false) := by
    apply Int.cast_injective (α := ℝ)
    rw [zmoment_cast,zmoment_cast,h _ hd]
  have hz (a : BitString n) : shift a (fun _ => false) = a := by funext; simp [shift]
  simp [zmoment,hz,sign_sum] at he
  omega

theorem CountRange.width (hd : 1 ≤ d) (h : CountRange n d t) :
    d + Nat.clog 2 (d+1) ≤ n := by
  obtain ⟨_,hh⟩ := h
  rw [le_min_iff] at hh
  have hp : 0 < (d+1)*2^(d-1) := by positivity
  have he : (d+1)*2^d ≤ 2^n := by
    rw [show 2^d = 2^(d-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hd], ← mul_assoc]
    omega
  have hn : d ≤ n := (pow_le_pow_iff_right₀ (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos d)).trans he)
  have hc : Nat.clog 2 (d+1) ≤ n-d := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^d)
    rw [← pow_add,Nat.sub_add_cancel hn]
    exact he
  omega

theorem countRange_of_density (hd : 1 ≤ d) (hl : d+1 ≤ L)
    (hdiv : (2 : ℤ)^L ∣ 2*(2^n-2*(t : ℤ)))
    (habs : (L : ℤ)*2^L + |2*(2^n-2*(t : ℤ))| ≤ 2^n*2) :
    CountRange n d t := by
  have hpow : (2 : ℤ)^(d+1) = 4*2^(d-1) := by
    rw [show d+1 = 2+(d-1) by omega,pow_add]
    norm_num
  have he : ((d : ℤ)+1) * (2 : ℤ)^(d+1) ≤ (L : ℤ)*2^L := by
    gcongr
    · exact_mod_cast hl
    · decide
  rw [hpow] at he
  have hlo : (d+1)*2^(d-1) ≤ t := by
    apply Int.ofNat_le.mp
    push_cast
    linarith only [he,habs,le_abs_self (2*(2^n-2*(t : ℤ)))]
  have hhi : (d+1)*2^(d-1) + t ≤ 2^n := by
    apply Int.ofNat_le.mp
    push_cast
    linarith only [he,habs,neg_le_abs (2*(2^n-2*(t : ℤ)))]
  have hn : d ≤ n := by
    apply (pow_le_pow_iff_right₀ (by decide : 1 < 2)).mp
    rw [show 2^d = 2^(d-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hd]]
    have : 2^(d-1) ≤ (d+1)*2^(d-1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have ha : (2 : ℤ)^(d+1) ∣ 2*2^n := by
    rw [← pow_succ']
    exact pow_dvd_pow _ (by omega)
  have hb := dvd_sub ha (dvd_trans (pow_dvd_pow _ hl) hdiv)
  rw [show 2*2^n-2*(2^n-2*(t : ℤ)) = 4*t by ring,hpow] at hb
  have hc := (mul_dvd_mul_iff_left (by decide : (4 : ℤ) ≠ 0)).mp hb
  exact ⟨by exact_mod_cast hc,le_min hlo (by omega)⟩

theorem Agreement.countRange (h : Agreement f g d) (hd : 2 ≤ d)
    (hn : ¬ IsTranslate f g) : CountRange n d (Phase.count f) := by
  obtain ⟨S,hs⟩ := (plainSystem f g).exists_minimal _ (mt (plain_realizes hd h) hn)
  have hl := plain_long hd h S hs.1 hs.2.1
  obtain ⟨hdiv,habs⟩ := hs.bound_with_mean (by positivity : (2 : ℤ)^n ≠ 0)
    (plain_expansion hd h) (fun x => selector_sq _ _ (embed x))
    (fun i hi => by rw [plain_corr hd h]; exact mul_ne_zero (by decide) ((mem_spectrum _ _).mp hi))
  have hx : ∑ x, plainSign f g x = 2*(2^n-2*(Phase.count f : ℤ)) := by
    simp [plainSign,embed,selector,Fintype.sum_prod_type,sum_add_distrib,sign_sum,
      h.count_eq (by omega),two_mul]
  rw [hx] at hdiv habs
  apply countRange_of_density (by omega) hl hdiv
  simpa [Plain,BitString] using habs

end QGCT.Masking
