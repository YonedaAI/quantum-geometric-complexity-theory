module

public import QGCT.Gap.TupleGuardBound
public import QGCT.Gap.CutBatch

/-!
# Reading every old output from a single Boolean function

A separate selector gates each signal. A fresh bit supplies
both constant cofaces, handles an empty pool, and guarantees
that the scalar output is always nonconstant.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Indicator

open PairTests.Isolation
open Slices.Lift (Post)

variable {v : Fin k → BooleanFunction n} {f : BooleanFunction n}


def pin (n : ℕ) (w : BitString (k+1)) : BitString n → BitString (n+(k+1)) :=
  fun x => Fin.append x w

def blank (k : ℕ) : BitString (k+1) := fun _ => false

def mark (j : Fin (k+1)) : BitString (k+1) := fun i => decide (i = j)

def part (v : Fin k → BooleanFunction n) (I : Finset (Fin k)) :
    BooleanFunction (n+(k+1)) :=
  fun x => x (Fin.natAdd n 0) || decide (∃ i ∈ I,
    x (Fin.natAdd n i.succ) = true ∧ v i (x ∘ Fin.castAdd (k+1)) = true)

def mux (v : Fin k → BooleanFunction n) := part v univ

theorem evaluate (v : Fin k → BooleanFunction n) (x : BitString n) (w : BitString (k+1)) :
    mux v (pin n w x) = (w 0 || decide (∃ i, w i.succ = true ∧ v i x = true)) := by
  have hl : Fin.append x w ∘ Fin.castAdd (k+1) = x := funext (Fin.append_left x w)
  apply Bool.eq_iff_iff.mpr
  simp [mux,part,pin,hl]

theorem inactive (v : Fin k → BooleanFunction n) (x : BitString n) :
    mux v (pin n (blank k) x) = false := by
  rw [evaluate]
  simp [blank]

theorem active (v : Fin k → BooleanFunction n) (x : BitString n) :
    mux v (pin n (mark 0) x) = true := by
  rw [evaluate]
  simp [mark]

theorem cofactor (v : Fin k → BooleanFunction n) (i : Fin k) :
    mux v ∘ pin n (mark i.succ) = v i := by
  funext x
  rw [Function.comp_apply,evaluate]
  simp [mark,(Fin.succ_ne_zero i).symm]

theorem nonconstant (v : Fin k → BooleanFunction n) : ¬ Static (mux v) := by
  rintro ⟨b,hb⟩
  let x : BitString n := fun _ => false
  have h := inactive v x
  have h' := active v x
  rw [hb] at h h'
  exact Bool.false_ne_true (h.symm.trans h')

theorem post_part (v : Fin k → BooleanFunction n) (I : Finset (Fin k)) :
    Post (inputs _ ∪ (fun g => g ∘ (fun x => x ∘ Fin.castAdd (k+1))) '' Set.range v)
      (part v I) (2*I.card) := by
  let U := inputs (n+(k+1)) ∪ (fun g => g ∘ (fun x => x ∘ Fin.castAdd (k+1))) '' Set.range v
  induction I using Finset.induction_on with
  | empty =>
    have he : part v ∅ = fun x => x (Fin.natAdd n 0) := by funext x; simp [part]
    rw [he,card_empty,mul_zero]
    exact Post.wire (Or.inl ⟨_,rfl⟩)
  | @insert i I hi ih =>
    let key := fun x : BitString (n+(k+1)) => x (Fin.natAdd n i.succ)
    let val := v i ∘ (fun x : BitString (n+(k+1)) => x ∘ Fin.castAdd (k+1))
    have hk : Post U key 0 := Post.wire (Or.inl ⟨_,rfl⟩)
    have hg : Post U val 0 := Post.wire (Or.inr ⟨v i,⟨i,rfl⟩,rfl⟩)
    have he : part v (insert i I) = fun x => part v I x || (key x && val x) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp [part,key,val]
      exact (or_congr Iff.rfl or_comm).trans or_assoc.symm
    rw [he,card_insert_of_notMem hi,show 2*(I.card+1) = 2*I.card+(0+0+1)+1 by omega]
    exact ih.or (hk.and hg)

end Indicator

end QGCT.Gap.Tuple
