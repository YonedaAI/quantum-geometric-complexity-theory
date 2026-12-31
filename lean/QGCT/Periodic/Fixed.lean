module

public import QGCT.Periodic.Rotation
public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Data.Set.Card

/-!
# Fixed points at every time in a prescribed window
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


variable {A : Type*} {x : A → ℕ} {L d : ℕ}

theorem fixed (w : Space x L) :
    (rot x L ^ d) w = w ↔ Function.Periodic w.2.val d := by
  rw [rotates]
  rcases w with ⟨a,f,hf⟩
  change (Sigma.mk a (⟨fun i => f (i+d),hf.advance d⟩ : {v : ℕ → Fin (x a) // Short L v})
    : Space x L) = ⟨a,f,hf⟩ ↔ _
  simp only [Sigma.mk.injEq,heq_eq_eq,true_and,Subtype.mk.injEq]
  exact funext_iff

def closed (x : A → ℕ) (hd : 0 < d) (hl : d ≤ L) :
    Strings x d ≃ Function.fixedPoints ⇑(rot x L ^ d) where
  toFun w := ⟨expand hd hl w,(fixed _).mpr (periodic hd w.2)⟩
  invFun w := ⟨w.val.1,fun i => w.val.2.val i.val⟩
  left_inv := by
    rintro ⟨a,f⟩
    have he : (fun i : Fin d => repeatWord hd f i.val) = f := by
      funext i
      simp [repeatWord,Nat.mod_eq_of_lt i.isLt]
    simp only [expand,he]
  right_inv := by
    rintro ⟨w,hw⟩
    have hp := (fixed w).mp hw
    have he : repeatWord hd (fun i => w.2.val i.val) = w.2.val := funext (reduce hp)
    simp [expand,he]

theorem count [Fintype A] (x : A → ℕ) (hd : 0 < d) (hl : d ≤ L) :
    (Function.fixedPoints ⇑(rot x L ^ d)).ncard = ∑ a, x a ^ d := by
  rw [← Set.fintypeCard_eq_ncard,← Fintype.card_congr (closed x hd hl),strings_card]

theorem lower [Fintype A] (x : A → ℕ) (hd : 0 < d) (hl : d ≤ L) :
    ∑ a, x a ^ d ≤ Fintype.card (Space x L) := by
  rw [← count x hd hl,← Set.fintypeCard_eq_ncard]
  exact Fintype.card_subtype_le _

end QGCT.Periodic
