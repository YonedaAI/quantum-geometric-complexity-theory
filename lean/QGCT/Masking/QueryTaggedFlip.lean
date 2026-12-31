module

public import QGCT.Masking.QueryTaggedSample
public import QGCT.Masking.QueryReflection

/-!
# A single centered measurement on the two anchor branches

Changing the sign of the branch using the anchor toggles that bit.
Subtracting the conjugate effect and centering at one half gives one
physical experiment with exactly the desired signed response.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum Noise
open scoped Classical

namespace Coherent.Tagged

open Coherent.Dense (Tuples)
open Coherent.Dense.Quadratic (pull pull_inner Sparse)

variable {n k q : ℕ} {J : Type} [Fintype J] {A : Module.End ℂ (Carrier n J)}

def toggle : Gate (Carrier n J) := flip (select_projection fun i => i.1.2.2.1)

theorem toggle_eval (z : J → Tuples n k) (b : Bool) (v : BooleanFunction n) :
    toggle (finger z b v) = finger z (!b) v := by
  change flipMap _ _ = _
  rw [flip_apply]
  apply PiLp.ext
  rintro ⟨⟨x,t,p,j⟩,r⟩
  cases p <;> cases b <;> simp [finger,pack,sign]

theorem toggle_prob (A : Module.End ℂ (Carrier n J)) (z : J → Tuples n k) (b)
    (v : BooleanFunction n) :
    prob (pull A toggle) (finger z b v) = prob A (finger z (!b) v) := by
  rw [prob,pull_inner,toggle_eval,prob]

theorem unit_all [Nonempty J] (z : J → Tuples n k) (b) (v : BooleanFunction n) :
    ‖finger z b v‖ = 1 := by
  cases b
  · exact unit z v
  rw [show true = !false by rfl,← toggle_eval,LinearIsometryEquiv.norm_map,unit]

theorem inner_all [Nonempty J] (z : J → Tuples n k) (f g : BooleanFunction n) (a b : Bool) :
    inner ℂ (finger z a f) (finger z b g) = ((if a = b then mean z f g else 0:ℝ):ℂ) := by
  cases a
  · cases b <;> simp [finger_inner]
  rw [← toggle.inner_map_map,toggle_eval,toggle_eval]
  cases b <;> simp [finger_inner]

def center (A : Module.End ℂ (Carrier n J)) :=
  ((1/2:ℝ):ℂ) • (1+A-pull A toggle)

theorem center_eval (A : Module.End ℂ (Carrier n J)) (x : Carrier n J) :
    prob (center A) x = (‖x‖^2 + prob A x - prob A (toggle x))/2 := by
  simp only [center,prob,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.add_apply,
    one_apply_eq_self,inner_smul_right,inner_sub_right,inner_add_right,pull_inner,
    Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,Complex.sub_re,Complex.add_re]
  rw [show (inner ℂ x x).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) x]
  ring

theorem center_effect (hA : IsEffect A) : IsEffect (center A) := by
  intro x
  rw [center_eval]
  have hh := hA (toggle x)
  rw [LinearIsometryEquiv.norm_map] at hh
  constructor <;> linarith [hA x,sq_nonneg ‖x‖]

theorem center_symm (hA : A.IsSymmetric) : (center A).IsSymmetric := by
  apply LinearMap.IsSymmetric.smul (Complex.conj_ofReal _)
  apply (LinearMap.IsSymmetric.one.add hA).sub
  intro x y
  rw [pull_inner]
  change inner ℂ (toggle.symm (A (toggle x))) y = _
  rw [← toggle.inner_map_map,toggle.apply_symm_apply,hA]

def response (A : Module.End ℂ (Carrier n J)) (z : J → Tuples n k) (v : BooleanFunction n) :=
  prob A (finger z false v) - prob A (finger z true v)

theorem response_eq (A : Module.End ℂ (Carrier n J)) (z : J → Tuples n k)
    (v : BooleanFunction n) (b : Bool) :
    sign b * response A z v = prob A (finger z b v) - prob A (finger z (!b) v) := by
  cases b <;> simp [sign,response]

theorem response_flip (A : Module.End ℂ (Carrier n J)) (z : J → Tuples n k)
    (v : BooleanFunction n) (b : Bool) : response A z (fun x => b ^^ v x) = response A z v := by
  unfold response
  rw [prob_flip,show true = !false from rfl,← toggle_prob,← toggle_prob,prob_flip]

theorem centered [Nonempty J] (hs : A.IsSymmetric) (hA : IsEffect A)
    (z : J → Tuples n k) (hq : Fintype.card J ≤ 2^q) :
    ∃ E : Experiment (n+2) (k+1), Sparse E (q+3) (fun _ => 0) ∧ ∀ f,
      E.accept f = (1 + sign (f (anchor n))*response A z (read f))/2 := by
  have ht : Fintype.card (Bool × J) ≤ 2^(q+1) := by
    rw [Fintype.card_prod,Fintype.card_bool,pow_succ']
    exact Nat.mul_le_mul_left _ hq
  obtain ⟨E,he,hh⟩ := Dense.Ridge.realizes (masks z) (length z) ht
    (center_symm hs) (center_effect hA)
  refine ⟨E,he,fun f => ?_⟩
  rw [hh,state_eq,center_eval,toggle_eval,unit_all,one_pow,response_eq]
  ring

end Coherent.Tagged

end QGCT.Masking
