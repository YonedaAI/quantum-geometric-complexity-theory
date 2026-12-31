module

public import QGCT.Masking.RigiditySpectrum

/-!
# A signed selector on two extra bits

The first additional bit negates the output. The last bit selects
the second function. When the squared spectra agree, the new sign
has one lifted Fourier character per active frequency. Prescribing
those characters positive at an input with last bit one gives a
translation and a global sign relating the two original functions.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Rigidity

variable {n k : ℕ} {f g : BooleanFunction n}

abbrev Domain (n : ℕ) := BitString n × Bool × Bool

def move (a x : Domain n) : Domain n :=
  (shift a.1 x.1, a.2.1 ^^ x.2.1, a.2.2 ^^ x.2.2)

theorem move_inv (a : Domain n) : Function.Involutive (move a) := by
  intro x
  have he : shift a.1 (shift a.1 x.1) = x.1 := by funext; simp [shift]
  simp [move,he]

def lifted (f g : BooleanFunction n) (w : BitString n) (x : Domain n) : ℤ :=
  chi w x.1 * zs x.2.1 * zs (x.2.2 && toggle f g w)

def system (f g : BooleanFunction n) : SignSystem (BitString n) (Domain n) where
  Y := lifted f g
  flag x := zs x.2.2
  act a := (move_inv a).toPerm _
  origin := (fun _ => false,false,false)
  sign_sq := by intro i x; simp [lifted,mul_pow]
  flag_sq := by intro x; simp
  sign_act := by
    intro w a x
    have he (b c d : Bool) : zs ((b ^^ c) && d) = zs (b && d) * zs (c && d) := by
      cases b <;> cases c <;> cases d <;> decide
    change lifted f g w (move a x) = _
    simp only [move,lifted,chi_shift,he,zs_xor]
    ring
  flag_act := by intro a x; exact zs_xor _ _
  sign_origin := by intro i; simp [lifted]
  flag_origin := rfl

def selector (f g : BooleanFunction n) (x : Domain n) : ℤ :=
  zs x.2.1 * if x.2.2 then zs (g x.1) else zs (f x.1)

theorem selector_sq (f g : BooleanFunction n) (x : Domain n) : selector f g x ^ 2 = 1 := by
  unfold selector
  split <;> simp [mul_pow]

theorem selector_sum (f g : BooleanFunction n) : ∑ x, selector f g x = 0 := by
  simp [Fintype.sum_prod_type,selector]
  exact sum_eq_zero fun _ _ => by ring

theorem selector_corr (hk : 0 < k) (h : EvenAgreement f g k) (w : BitString n) :
    corr (system f g).Y (selector f g) w = 4 * coeff f w := by
  have he (x : BitString n) : ∑ a : Bool, ∑ b : Bool,
      selector f g (x,a,b) * (system f g).Y w (x,a,b) =
      2 * (zs (f x) * chi w x + zs (g x) * chi w x * zs (toggle f g w)) := by
    simp [system,lifted,selector]
    ring
  rw [corr]
  simp only [Fintype.sum_prod_type,he, ← mul_sum,sum_add_distrib, ← sum_mul]
  change 2 * (coeff f w + coeff g w * zs (toggle f g w)) = _
  rw [coeff_toggle hk h,mul_assoc,zs_mul_self]
  ring

theorem inversion_on_spectrum (f : BooleanFunction n) (x : BitString n) :
    ∑ w ∈ spectrum f, coeff f w * chi w x = (2 : ℤ)^n * zs (f x) := by
  rw [← inversion]
  apply sum_subset (subset_univ _)
  intro w _ hw
  simp [show coeff f w = 0 by simpa using hw]

theorem selector_expansion (hk : 0 < k) (h : EvenAgreement f g k) (x : Domain n) :
    (2 : ℤ)^n * selector f g x = ∑ w ∈ spectrum f, coeff f w * (system f g).Y w x := by
  rcases x with ⟨u,a,t⟩
  cases t with
  | false =>
    simp only [selector,Bool.false_eq_true,↓reduceIte,system,lifted,Bool.false_and,zs_false,
      mul_one,← mul_assoc,← sum_mul,inversion_on_spectrum]
    ring
  | true =>
    have he (w : BitString n) : coeff f w * (system f g).Y w (u,a,true) =
        coeff g w * chi w u * zs a := by
      simp only [system,lifted,Bool.true_and,coeff_toggle hk h]
      ring
    simp only [selector,↓reduceIte,he,← sum_mul,spectrum_eq hk h,inversion_on_spectrum]
    ring

theorem realizes_variant (hk : 0 < k) (h : EvenAgreement f g k)
    (hr : (system f g).Realizes (spectrum f)) :
    ∃ a : BitString n, ∃ b : Bool, ∀ x, f x = (g (shift a x) ^^ b) := by
  obtain ⟨⟨a,b,t⟩,ht,hy⟩ := hr
  have he : t = true := by
    change zs t = -1 at ht
    exact zs_injective (ht.trans zs_true.symm)
  subst t
  let u : Domain n := (a,b,true)
  have hi (x : Domain n) : selector f g x = selector f g (move u x) := by
    apply mul_left_cancel₀ (by positivity : (2 : ℤ)^n ≠ 0)
    rw [selector_expansion hk h, selector_expansion hk h]
    apply sum_congr rfl
    intro w hw
    change _ = coeff f w * (system f g).Y w ((system f g).act u x)
    rw [(system f g).sign_act, show (system f g).Y w u = 1 from hy w hw,one_mul]
  refine ⟨a,b,fun x => zs_injective ?_⟩
  have hh := hi (x,false,false)
  simpa [move,u,selector,zs_xor,mul_comm] using hh

end Rigidity

end QGCT.Masking
