module

public import QGCT.Centered.Renaming
public import QGCT.Cycles.OneBit

/-!
# Stacking one-bit observations at a common period
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Centered

open Cslib Matrix QGCT.Transport QGCT.GeometricComplexity QGCT.Cycles
variable {α Λ I J : Type*} {t : ℕ}

def tagged (f : Λ → I → J) (z : Λ × I) := (z.1,f z.1 z.2)

def layerPerm (e : Λ → Equiv.Perm I) : Equiv.Perm (Λ × I) where
  toFun z := (z.1,e z.1 z.2)
  invFun z := (z.1,(e z.1).symm z.2)
  left_inv _ := by simp
  right_inv _ := by simp

lemma layer_pow (e : Λ → Equiv.Perm I) (a : Λ) (i : I) (r : ℕ) :
    ((layerPerm e)^r) (a,i) = (a, (e a ^ r) i) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ',pow_succ' (e a),Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih]
    rfl

lemma phase_at {f g : I → J} {p r : ℕ} (c : PhaseCycle f g p) (he : p = r) (i : I) :
    c.height (f i) < r ∧ c.height (g i) = (c.height (f i)+1)%r ∧ (c.move^r) i=i := by
  subst r
  exact c.step i

variable {F G : Λ → I → J} (hit : Λ → Prop) (ht : 0 < t)
    (c : ∀ a, PhaseCycle (F a) (G a) (if hit a then 2*t else t))

def assemble (ht : 0 < t) (c : ∀ a, PhaseCycle (F a) (G a) (if hit a then 2*t else t)) : Clock t (tagged F) (tagged G) where
  pos := ht
  move := layerPerm (fun a => (c a).move)
  link := fun ⟨a,i⟩ => Prod.ext rfl ((c a).link i)
  long b := hit b.1
  constant _ := Iff.rfl
  height b := (c b.1).height b.2
  high := by
    rintro ⟨a,i⟩ h
    change hit a at h
    obtain ⟨hi,hj,hk⟩ := phase_at (c a) (ite_eq_left h) i
    refine ⟨hi,hj,?_⟩
    rw [layer_pow,hk]
  low := by
    rintro ⟨a,i⟩ h
    change ¬ hit a at h
    obtain ⟨hi,hj,hk⟩ := phase_at (c a) (ite_eq_right h) i
    refine ⟨hi,hj,?_⟩
    rw [layer_pow,hk]

theorem short_assemble [Fintype Λ] [Fintype I] :
    (assemble hit ht c).shortCount =
       Fintype.card {a // ¬hit a} * Fintype.card I := by
  rw [← Fintype.card_prod]
  apply Fintype.card_congr
  exact
    { toFun := fun x => (⟨x.val.1,x.property⟩,x.val.2)
      invFun := fun x => ⟨(x.1.val,x.2),x.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
end QGCT.Centered
