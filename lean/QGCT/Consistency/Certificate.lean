module

public import QGCT.Consistency.Either

/-!
# A lower bound with only one short nondeterministic branch

Choose a single accepting run for each desired point in the retained
columns. On the opposite sign, require only absence of any accepting
branch. No time, space, or halting restriction is imposed there.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Catalog.Split.Parity

namespace Panel

variable {u v : BitString d}

open Coins

variable {Y : Finset (BitString d)} {h a T S : ℕ} {Q : Type}
  {P : MultiTapePTM k Bool Q}

open Trail

variable {N : MultiTapeNTM k Bool Q} {e : Bool}

structure Certificate (N : MultiTapeNTM k Bool Q) (Y : Finset (BitString d)) (e : Bool) (p q T S : ℕ) where
  runs : ∀ z : Side Y e, Paths.Record N (input p q z.val) T S
  sound : ∀ z ∈ cells Y, N.Accepts (input p q z) → Parity.target z = e

variable (H : Certificate N Y e p q T S)

def Certificate.label (i : Mark p q) (z : Side Y e) :=
  (H.runs z).label (Parity.cut d i)

include H

theorem Certificate.mixed (i : Mark p q) {x y : Side Y e}
    (he : H.label i x = H.label i y) : Parity.target (x.val.1,y.val.2) = e := by
  have hx : Trail.Face (Parity.cut d i) true (input p q x.val) (input p q (x.val.1,y.val.2)) :=
    from_left (by simp only [input,word_length]) (by simp only [input,Parity.take])
  have hy : Trail.Face (Parity.cut d i) false (input p q y.val) (input p q (x.val.1,y.val.2)) :=
    from_right (by simp only [input,word_length]) (by simp only [input,Parity.drop])
  exact H.sound _ (mem_cells.mpr ((mem_cells (z := y.val)).mp y.property.1))
    (Paths.splice (Parity.inside d i).1 hx hy (H.runs x) (H.runs y) he)

theorem Certificate.augmented (i : Mark p q) :
    ∃ u : Side Y e → BitString d, Function.Injective (fun z => (u z,H.label i z)) := by
  apply Paths.augment
  intro w
  apply side_small
  let _ : DecidablePred (fun x => H.label i x = w) := fun _ => Classical.propDecidable _
  exact fun _ hx _ hy => H.mixed i ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

variable [Finite Q]

theorem Certificate.cost (i : Mark p q) (hh : 2 ≤ h) (hy : 2^h ≤ Y.card) :
    Fintype.card (Side Y e)*(h-3) ≤ costBits k Q T S * ∑ z, (H.label i z).length := by
  let _ := Fintype.ofFinite Q
  have hu := card_canonicalSnapshot_lt_two_pow k (min S (k*(T+1))) Q
  have hb : 0 < costBits k Q T S := by
    have hs : 0 < Nat.size (3*(Nat.card Q+1)) := Nat.size_pos.mpr (by omega)
    unfold costBits snapshotBitBudget
    omega
  obtain ⟨u,hi⟩ := H.augmented i
  have hh := total_length (S := univ) (h := d+h-2) (u := u) (w := H.label i)
    hu hb hi.injOn (by rw [card_univ]; exact side_count e hh hy)
  rwa [card_univ,show d+h-2-d-1 = h-3 by omega] at hh

theorem Certificate.average (hh : 2 ≤ h) (hy : 2^h ≤ Y.card) :
    Fintype.card (Side Y e)*(gapLength p q*(h-3)) ≤
      costBits k Q T S * ∑ z, (H.runs z).steps := by
  have hh := sum_le_sum (s := univ) (fun i _ => H.cost i hh hy)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_left_comm,← mul_sum,sum_comm] at hh
  exact hh.trans (Nat.mul_le_mul_left _ (sum_le_sum fun z _ =>
    (H.runs z).crossings (Parity.cut_inj d)))

theorem Certificate.product (hh : 2 ≤ h) (hy : 2^h ≤ Y.card) :
    gapLength p q*(h-3) ≤ costBits k Q T S*T := by
  apply Nat.le_of_mul_le_mul_left _ ((Nat.two_pow_pos _).trans_le (side_count e hh hy))
  refine (H.average hh hy).trans ?_
  calc
    _ ≤ costBits k Q T S * ∑ _z : Side Y e, T :=
      Nat.mul_le_mul_left _ (sum_le_sum (fun z _ => (H.runs z).steps_le))
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul]; ring



end Panel

end QGCT.Consistency
