module

public import QGCT.Masking.NoiseDefect

/-!
# A common correction for all approximate symmetries

Choose a representative of each relative row. Randomly translate
this choice for the whole cube, and extend the representative's bit
by the prescribed output flips. The expected number of edits is
bounded by the largest individual symmetry defect.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {n k : ℕ} {f g : BooleanFunction n} {v : BitString n} {b : Bool} {ε : ℝ}

def edits (f g : BooleanFunction n) := #{x | f x ≠ g x}

def representative (g : BooleanFunction n) (x : BitString n) :=
  Function.invFun (relative g) (relative g x)

theorem rep_relative (g : BooleanFunction n) (x : BitString n) :
    relative g (representative g x) = relative g x :=
  Function.invFun_eq ⟨x,rfl⟩

theorem rep_symmetry (g : BooleanFunction n) (x : BitString n) :
    Symmetry g (shift x (representative g x)) (g x ^^ g (representative g x)) := by
  apply collision
  intro a
  have he := congrFun (rep_relative g x) a
  simp only [relative,shift_right_zero] at he
  have hx (u w y z : Bool) : (u ^^ w) = (y ^^ z) → z = (w ^^ (y ^^ u)) := by decide +revert
  exact hx _ _ _ _ he

theorem Symmetry.rep_eq (h : Symmetry g v b) (x : BitString n) :
    representative g (shift v x) = representative g x := by
  have he : relative g (shift v x) = relative g x := by
    funext a
    have hx (p q t : Bool) : ((p ^^ t) ^^ (q ^^ t)) = (p ^^ q) := by decide +revert
    simp only [relative,← shift_assoc,h _,hx]
  unfold representative
  rw [he]

def repair (f g : BooleanFunction n) (a x : BitString n) : Bool :=
  let y := shift a x
  let r := representative g y
  f (shift a r) ^^ (g y ^^ g r)

theorem repair_signed (f g : BooleanFunction n) (a : BitString n) :
    SignedReadout (repair f g a) g := by
  apply signedReadout_iff.mpr
  intro v b h x
  have he : shift a (shift v x) = shift v (shift a x) := by
    rw [shift_assoc,shift_assoc,shift_comm a v]
  have hx (p q r t : Bool) : (p ^^ ((q ^^ t) ^^ r)) =
      ((p ^^ (q ^^ r)) ^^ t) := by decide +revert
  simp only [repair,he,h.rep_eq,h _,hx]

theorem repair_sum (f g : BooleanFunction n) :
    ∑ a, edits f (repair f g a) =
      ∑ y, failures f (shift y (representative g y)) (g y ^^ g (representative g y)) := by
  have hc (p : BitString n → Prop) [DecidablePred p] : #{x | p x} =
      ∑ x, if p x then 1 else 0 := by rw [sum_boole,Nat.cast_id]
  simp only [edits,failures,hc]
  rw [sum_comm,sum_comm (s := univ) (t := univ) (f := fun y x =>
    if f (shift (shift y (representative g y)) x) ≠ (f x ^^ (g y ^^ g (representative g y)))
      then (1:ℕ) else 0)]
  apply sum_congr rfl
  intro x _
  apply Fintype.sum_equiv (Rigidity.translate x)
  intro a
  have he (r) : shift (shift (shift x a) r) x = shift a r := by
    rw [shift_comm _ x,shift_assoc x,shift_twice]
  have hx (p q t : Bool) : (p ≠ (q ^^ t)) ↔ (q ≠ (p ^^ t)) := by decide +revert
  change (if f x ≠ repair f g a x then 1 else 0) =
    if f (shift (shift (shift x a) (representative g (shift x a))) x) ≠
      (f x ^^ (g (shift x a) ^^ g (representative g (shift x a)))) then 1 else 0
  rw [he,shift_comm x a]
  exact if_congr (hx _ _ _) rfl rfl

theorem simultaneous (f g : BooleanFunction n) :
    ∃ u, SignedReadout u g ∧ ∃ v b, Symmetry g v b ∧ edits f u ≤ failures f v b := by
  by_contra! h
  apply (repair_sum f g).le.not_gt
  refine sum_lt_sum_of_nonempty univ_nonempty (fun a _ => ?_)
  exact h _ (repair_signed f g a) _ _ (rep_symmetry g a)

theorem EvenClose.repair (h : EvenClose f g k ε) (hk : 0 < k) (he : ε ≤ 1/2) :
    ∃ u, SignedReadout u g ∧ (k:ℝ) * edits f u ≤ ε * 2^n := by
  obtain ⟨u,hu,v,b,hg,hd⟩ := simultaneous f g
  exact ⟨u,hu,le_trans (by gcongr) (h.failures_le hg hk he)⟩

theorem TVClose.repair (h : TVClose f g (2*k) ε) (hk : 0 < k) (he : ε ≤ 1/4) :
    ∃ u, SignedReadout u g ∧ (k:ℝ) * edits f u ≤ 2 * ε * 2^n :=
  EvenClose.repair (h.entries _ le_rfl) hk (by linarith)

end Noise

end QGCT.Masking
