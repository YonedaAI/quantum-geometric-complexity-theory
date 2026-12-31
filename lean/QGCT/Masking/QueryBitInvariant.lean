module

public import QGCT.Masking.QueryBitDecision

/-!
# Translation invariance forces full input support

Every nonconstant invariant of a single Boolean table has every input
coordinate essential. This applies in particular to the one-bit cutoff,
regardless of the order, list length, or presence of repeated labels.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Cslib.Circuits
open Cslib.Circuits.Boolean (interpretation)

namespace Coherent.Binary

variable {n N m t : ℕ} (e : BitString n ≃ Fin N)
  {R : BooleanFunction N} {z : Fin m → BitString n}
  {u f g : BooleanFunction n}

def Invariant (R : BooleanFunction N) : Prop :=
  ∀ g a, R (Table.encode e (translates g a)) = R (Table.encode e g)

theorem toggle_shift (g : BooleanFunction n) (a x : BitString n) :
    translates (Coherent.toggle x g) a = Coherent.toggle (shift a x) (translates g a) := by
  funext i
  have he : shift a i = x ↔ i = shift a x := by
    constructor
    · intro h
      rw [← h,shift_twice]
    intro h
    rw [h,shift_twice]
  simp [translates,Coherent.toggle,flipSet,he]

theorem Invariant.support (h : Invariant e R)
    (hf : R (Table.encode e f) = true) (hg : R (Table.encode e g) = false)
    {S : Finset (Fin N)} (hd : DependsOn R (S : Set (Fin N))) : S = univ := by
  apply eq_univ_of_forall
  intro i
  by_contra hi
  let a := e.symm i
  have hu (v : BooleanFunction n) :
      R (Table.encode e (Coherent.toggle a v)) = R (Table.encode e v) := by
    apply hd
    intro j hj
    have hn : e.symm j ≠ a := fun hh => hi (e.symm.injective hh ▸ hj)
    simp [Table.encode,Coherent.toggle,flipSet,hn]
  have hv (x : BitString n) (v : BooleanFunction n) :
      R (Table.encode e (Coherent.toggle x v)) = R (Table.encode e v) := by
    rw [← h _ (shift x a),toggle_shift,shift_comm (shift x a) x,shift_twice,hu,h]
  let p : BooleanFunction n → ℂ := fun v => if R (Table.encode e v) then 1 else 0
  have hp (x) (v) : |(derivative p x v).re| ≤ 0 := by simp [derivative_abs,p,hv]
  have hh := derivative_global le_rfl hp f g
  norm_num [p,hf,hg] at hh

theorem Invariant.size (h : Invariant e R)
    (hf : R (Table.encode e f) = true) (hg : R (Table.encode e g) = false) :
    N ≤ 1 + Moments.size R := by
  obtain ⟨c,hc,hs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single R)
  have hd : DependsOn R (c.inputSupport : Set (Fin N)) := by
    intro x y h
    exact congrFun (hc.dependsOn h) 0
  have he := c.card_inputSupport_le_cost_binaryCost
  rw [h.support e hf hg hd,card_univ,Fintype.card_fin] at he
  rw [Moments.size,← hs]
  exact he.trans (Nat.add_le_add_left c.program.cost_binaryCost_le _)

theorem low_invariant (u : BooleanFunction n) (z : Fin m → BitString n) (t : ℕ) :
    Invariant e (low e (labelled u z) t) := by
  intro f a
  apply Bool.eq_iff_iff.mpr
  rw [low_iff,low_iff,translated]

theorem low_size (h : (labelled u z).Below g t) :
    N ≤ 1 + size (low e (labelled u z) t) := by
  apply (low_invariant e u z t).size e ((low_iff e _ _).mpr h) (g := u)
  exact Bool.eq_false_iff.mpr (mt (low_iff e _ _).mp (labelled_high u z))

end Coherent.Binary

end QGCT.Masking
