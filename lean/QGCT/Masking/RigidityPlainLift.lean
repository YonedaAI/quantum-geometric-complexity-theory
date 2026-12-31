module

public import QGCT.Masking.RigidityMean
public import QGCT.Masking.RigiditySharp

/-!
# A selector without the output flip

For agreement at all orders through a bound we may use every
zero-sum spectral relation, including odd relations. Restricting
the selector to a fixed output sign removes one coordinate and
retains the constant coefficient in the counting bound.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Rigidity

variable {n d ℓ : ℕ} {f g : BooleanFunction n}

abbrev Plain (n : ℕ) := BitString n × Bool

def embed (x : Plain n) : Domain n := (x.1,false,x.2)

def plainSign (f g : BooleanFunction n) (x : Plain n) : ℤ := selector f g (embed x)

def plainAct (a x : Plain n) : Plain n := (shift a.1 x.1,a.2 ^^ x.2)

theorem plainAct_inv (a : Plain n) : Function.Involutive (plainAct a) := by
  intro x
  have he : shift a.1 (shift a.1 x.1) = x.1 := by funext; simp [shift]
  simp [plainAct,he]

def plainSystem (f g : BooleanFunction n) : SignSystem (BitString n) (Plain n) where
  Y i x := (system f g).Y i (embed x)
  flag x := zs x.2
  act a := (plainAct_inv a).toPerm _
  origin := (fun _ => false,false)
  sign_sq i x := (system f g).sign_sq i (embed x)
  flag_sq _ := zs_sq _
  sign_act i a x := (system f g).sign_act i (embed a) (embed x)
  flag_act _ _ := zs_xor _ _
  sign_origin := (system f g).sign_origin
  flag_origin := rfl

theorem agreement_square (hd : 2 ≤ d) (h : Agreement f g d) : EvenAgreement f g 1 :=
  h _ hd

theorem plain_expansion (hd : 2 ≤ d) (h : Agreement f g d) (x : Plain n) :
    (2 : ℤ)^n * plainSign f g x = ∑ w ∈ spectrum f, coeff f w * (plainSystem f g).Y w x :=
  selector_expansion (by decide : 0 < 1) (agreement_square hd h) (embed x)

theorem plain_corr (hd : 2 ≤ d) (h : Agreement f g d) (w : BitString n) :
    corr (plainSystem f g).Y (plainSign f g) w = 2 * coeff f w := by
  have he (x : BitString n) : ∑ t : Bool,
      plainSign f g (x,t) * (plainSystem f g).Y w (x,t) =
      zs (f x) * chi w x + zs (g x) * chi w x * zs (toggle f g w) := by
    simp [plainSign,embed,system,plainSystem,lifted,selector]
    ring
  rw [corr]
  simp only [Fintype.sum_prod_type,he,sum_add_distrib, ← sum_mul]
  change coeff f w + coeff g w * zs (toggle f g w) = _
  rw [coeff_toggle (by decide : 0 < 1) (agreement_square hd h),mul_assoc,zs_mul_self]
  ring

theorem plain_realizes (hd : 2 ≤ d) (h : Agreement f g d)
    (hr : (plainSystem f g).Realizes (spectrum f)) : IsTranslate f g := by
  obtain ⟨⟨a,t⟩,ht,hy⟩ := hr
  have he : t = true := by
    change zs t = -1 at ht
    exact zs_injective (ht.trans zs_true.symm)
  subst t
  let u : Plain n := (a,true)
  have hi (x : Plain n) : plainSign f g x = plainSign f g (plainAct u x) := by
    apply mul_left_cancel₀ (by positivity : (2 : ℤ)^n ≠ 0)
    rw [plain_expansion hd h, plain_expansion hd h]
    apply sum_congr rfl
    intro w hw
    change _ = coeff f w * (plainSystem f g).Y w ((plainSystem f g).act u x)
    rw [(plainSystem f g).sign_act,show (plainSystem f g).Y w u = 1 from hy w hw,one_mul]
  refine ⟨a,funext fun x => zs_injective ?_⟩
  simpa [plainAct,u,plainSign,embed,selector] using hi (x,false)

theorem all_coeff_product (h : Agreement f g d) (hle : ℓ ≤ d) (w : Fin ℓ → BitString n)
    (hw : ∀ a, ∏ i, chi (w i) a = 1) :
    ∏ i, coeff f (w i) = ∏ i, coeff g (w i) := by
  apply mul_left_cancel₀ (by positivity : (2 : ℤ)^n ≠ 0)
  rw [← tensor_coeff f w hw,← tensor_coeff g w hw]
  apply sum_congr rfl
  intro xs _
  apply congrArg (· * _)
  apply Int.cast_injective (α := ℝ)
  rw [zmoment_cast,zmoment_cast,h _ hle]

theorem plain_long (hd : 2 ≤ d) (h : Agreement f g d) (S : Finset (BitString n))
    (hs : S ⊆ spectrum f) (hr : (plainSystem f g).Relation S) : d+1 ≤ S.card := by
  have hw (a : BitString n) : ∏ w ∈ S, chi w a = 1 := by
    simpa [block,plainSystem,embed,system,lifted] using hr (a,false)
  have hu : ∏ w ∈ S, zs (toggle f g w) = -1 := by
    simpa [block,plainSystem,embed,system,lifted] using hr (fun _ => false,true)
  by_contra! hn
  let w (i : Fin S.card) := (S.equivFin.symm i).val
  have he (F : BitString n → ℤ) : ∏ i, F (w i) = ∏ x ∈ S, F x := by
    rw [← prod_coe_sort S F]
    exact Fintype.prod_equiv S.equivFin.symm (fun i => F (w i)) (fun x => F x.val) fun _ => rfl
  have hh := all_coeff_product h (show S.card ≤ d by omega) w
    fun a => (he (fun x => chi x a)).trans (hw a)
  rw [he,he] at hh
  have hp : ∏ w ∈ S, coeff f w ≠ 0 :=
    prod_ne_zero_iff.mpr fun w hW => (mem_spectrum _ _).mp (hs hW)
  simp only [coeff_toggle (by decide : 0 < 1) (agreement_square hd h),
    prod_mul_distrib,hu,mul_neg_one] at hh
  omega

end Rigidity

end QGCT.Masking
