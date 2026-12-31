module

public import QGCT.Catalog.SATPathFiber

/-!
# The cost of accepting SAT nondeterministically

Choose one accepting path for each positive panel instance and use
that same path at every cut. At most d bits of side information
are enough to recover a positive instance inside one label fiber.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Paths

open Trail

variable {N : MultiTapeNTM k Bool Q} {x y z : List Bool}
  {a a' : Cfg k Bool Q x} {b' : Cfg k Bool Q y} {c : Cfg k Bool Q z}
  {l u v : List (MultiTapeTM k Bool Q)} {e : Bool}

open Parity

variable {q : ℕ}

structure Positive (N : MultiTapeNTM k Bool Q) (d p q T S : ℕ) where
  runs : ∀ z : Yes d, Record N (input p q z.val) T S
  sound : ∀ z : Point d, N.Accepts (input p q z) → Parity.target z = true

variable (H : Positive N d p q T S)

def Positive.label (i : Mark p q) (z : Yes d) :=
  (H.runs z).label (Parity.cut d i)

include H

theorem Positive.mixed (i : Mark p q) {x y : Yes d}
    (he : H.label i x = H.label i y) : Parity.target (x.val.1,y.val.2) = true := by
  have hx : Trail.Face (Parity.cut d i) true (input p q x.val) (input p q (x.val.1,y.val.2)) :=
    from_left (by simp only [input,word_length]) (by simp only [input,Parity.take])
  have hy : Trail.Face (Parity.cut d i) false (input p q y.val) (input p q (x.val.1,y.val.2)) :=
    from_right (by simp only [input,word_length]) (by simp only [input,Parity.drop])
  exact H.sound _ (splice (Parity.inside d i).1 hx hy (H.runs x) (H.runs y) he)

theorem Positive.augmented (i : Mark p q) :
    ∃ u : Yes d → BitString d, Function.Injective (fun z => (u z,H.label i z)) := by
  apply augment
  intro w
  apply small
  let _ : DecidablePred (fun x => H.label i x = w) := fun _ => Classical.propDecidable _
  exact fun _ hx _ hy => H.mixed i ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

variable [Finite Q]

theorem Positive.cost (i : Mark p q) (hd : 2 ≤ d) :
    Fintype.card (Yes d)*(d-3) ≤ costBits k Q T S * ∑ z, (H.label i z).length := by
  let _ := Fintype.ofFinite Q
  have hu := card_canonicalSnapshot_lt_two_pow k (min S (k*(T+1))) Q
  have hb : 0 < costBits k Q T S := by
    have hs : 0 < Nat.size (3*(Nat.card Q+1)) := Nat.size_pos.mpr (by omega)
    unfold costBits snapshotBitBudget
    omega
  obtain ⟨u,hi⟩ := H.augmented i
  have hh := total_length (S := univ) (h := 2*d-2) (u := u) (w := H.label i)
    hu hb hi.injOn (by rw [card_univ]; exact yes_count hd)
  rwa [card_univ,show 2*d-2-d-1 = d-3 by omega] at hh

theorem Positive.average (hd : 2 ≤ d) :
    Fintype.card (Yes d)*(gapLength p q*(d-3)) ≤
      costBits k Q T S * ∑ z, (H.runs z).steps := by
  have hh := sum_le_sum (s := univ) (fun i _ => H.cost i hd)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_left_comm,← mul_sum,sum_comm] at hh
  exact hh.trans (Nat.mul_le_mul_left _ (sum_le_sum fun z _ =>
    (H.runs z).crossings (Parity.cut_inj d)))

theorem Positive.product (hd : 2 ≤ d) :
    gapLength p q*(d-3) ≤ costBits k Q T S*T := by
  apply Nat.le_of_mul_le_mul_left _ ((Nat.two_pow_pos _).trans_le (yes_count hd))
  refine (H.average hd).trans ?_
  calc
    _ ≤ costBits k Q T S * ∑ _z : Yes d, T :=
      Nat.mul_le_mul_left _ (sum_le_sum (fun z _ => (H.runs z).steps_le))
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul]; ring


end Paths

end QGCT.Catalog.Split
