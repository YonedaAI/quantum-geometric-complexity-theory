module

public import QGCT.Masking.QuerySignalPrecision

/-!
# Repairing a table that is almost invariant on every kernel direction
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

variable {β γ δ : ℝ}

variable {P : Chart n m} {q : ℕ}

open Noise (weight failures shift_assoc)

def patched (P : Chart n m) (f : BooleanFunction n) (a : BitString n) : BooleanFunction n :=
  fun x => f (shift a (P.lift (P.drop (shift a x))))

theorem patched_fixed (P : Chart n m) (f : BooleanFunction n) (a : BitString n) :
    P.Fixed (patched P f a) := by
  intro x y he
  simp only [patched,P.down,he]

theorem patch_total (P : Chart n m) (f : BooleanFunction n) :
    ∑ a, Noise.edits f (patched P f a) =
      ∑ y, weight (diff f (shift y (P.lift (P.drop y)))) := by
  have hh (v : BitString n) : weight (diff f v) =
      ∑ x, if f x = f (shift v x) then 0 else 1 := by
    rw [diff,Noise.weight_combine,edits_sum]
    rfl
  simp only [edits_sum,hh]
  rw [sum_comm,sum_comm (s := univ) (t := univ) (f := fun y x =>
    if f x = f (shift (shift y (P.lift (P.drop y))) x) then (0:ℕ) else 1)]
  apply sum_congr rfl
  intro x _
  apply Fintype.sum_equiv (Rigidity.translate x)
  intro a
  have he (r) : shift (shift (shift x a) r) x = shift a r := by
    rw [shift_comm _ x,shift_assoc x,shift_twice]
  rw [Rigidity.translate_apply,he,patched,shift_comm x a]

theorem patch_kernel (h : ∀ v, P.drop v = origin m → weight (diff f v) ≤ q) :
    ∃ u, P.Fixed u ∧ Noise.edits f u ≤ q := by
  by_contra! hh
  apply (patch_total P f).le.not_gt
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro y _
  exact (h _ (by rw [P.down,P.section_id,shift_self])).trans_lt
    (hh _ (patched_fixed P f y))

theorem comm_diff (f : BooleanFunction n) (v x : BitString n) :
    diff (diff f x) v = diff (diff f v) x := by
  funext y
  simp only [diff,combine,translates,shift_assoc,shift_comm v x]
  exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
    ((a ^^ c) ^^ (b ^^ d)) by decide) _ _ _ _

theorem second_light (f : BooleanFunction n) (v x : BitString n) (b : Bool) :
    weight (diff (diff f x) v) ≤ 2 * failures f v b := by
  let h := combine (diff f v) (fun _ => b)
  have hh : weight h = failures f v b := by
    rw [show h = _ from rfl,Noise.weight_combine]
    unfold Noise.edits failures
    congr 1
    ext y
    rw [mem_filter,mem_filter]
    exact and_congr_right fun _ =>
      (show ∀ a b c : Bool, (a ^^ b) ≠ c ↔ b ≠ (a ^^ c) by decide) _ _ _
  have he : diff h x = diff (diff f v) x := by
    rw [show h = _ from rfl,Noise.diff_combine,Noise.diff_const]
    funext y
    simp [combine,emptyTable]
  rw [comm_diff,← he,← hh,two_mul]
  exact (Noise.weight_add h (translates h x)).trans_eq (by rw [Noise.weight_translate])

end Coherent.Quotients.Fusion

end QGCT.Masking
