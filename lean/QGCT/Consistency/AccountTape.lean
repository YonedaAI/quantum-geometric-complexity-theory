module

public import QGCT.Consistency.Ternary

/-!
# Constructing an account for an actual CSLib computation

The fixed allowance per boundary is b+K+2. The remaining bit
length is exactly the standard snapshot budget times the number
of crossings. Summing charges the real movement of the input
head on a negative instance.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Stack

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {x y z : Word}

open QGCT.Catalog.Split QGCT.Consistency.Frame QGCT.Consistency.Locks

variable {K h r t T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {G : Word → BitString K}

open QGCT.Consistency.Messages


variable {w : Word} {L : Word → Word} {col : Name d → BitString b}

section

variable [Finite Q] (H : Presentation M L w p (univ : Finset (Name d)) K T S)

def record (a : Position d) (i : Name d) :=
  encoded (valid (H.run i (mem_univ _)) (H.short i (mem_univ _)) (mark w p a))

def header (M : MultiTapeTM k Bool Q) (w : Word) (p K T : ℕ) (col : Name d → BitString b)
    (a : Position d) (i : Name d) : BitString (b+K) :=
  Fin.append (col i) (cursor K (progress (shots M (entry w p i i) T (mark w p a))))

def message (col : Name d → BitString b) (a : Position d) (i : Name d) :=
  List.ofFn (header M w p K T col a i) ++ record H a i

theorem size (col : Name d → BitString b) (a : Position d) (i : Name d) :
    (message H col a i).length - (b+K+2) =
      costBits k Q T S * crossingCount M (entry w p i i) T (mark w p a) := by
  rw [message,List.length_append,List.length_ofFn,record,encoded_length,costBits]
  omega

theorem bounded (col : Name d → BitString b) (i : Name d) :
    (∑ a : Position d, ((message H col a i).length-(b+K+2))) ≤ costBits k Q T S*T := by
  have hh := sum_crossingCount_le_moveStepCount M (entry w p i i) T
    (univ.image (@mark d w p))
  rw [sum_image (Frame.injective w p).injOn] at hh
  simp_rw [size,← mul_sum]
  exact Nat.mul_le_mul_left _ (hh.trans (moveStepCount_le _ _ _))

theorem agrees (hc : Colors L w p univ col) (a : Position d) (i j : Name d)
    (hs : side a i = side a j) (he : message H col a i ++ x = message H col a j ++ y) :
    x = y ∧ Same L w p i j := by
  simp only [message,List.append_assoc] at he
  have hg := List.ofFn_injective (List.append_inj_left he (by simp))
  have hr := List.append_inj_right he (by simp)
  obtain ⟨hu,hk⟩ := append_inj hg
  have hf := hc i (mem_univ _) j (mem_univ _) hu
  let U := valid (H.run i (mem_univ _)) (H.short i (mem_univ _)) (mark w p a)
  let V := valid (H.run j (mem_univ _)) (H.short j (mem_univ _)) (mark w p a)
  obtain ⟨hl,hxy⟩ := encoded_eq U V hr
  have hx := U.recovers V hf hk hl
  rw [shots_eq,shots_eq] at hx
  exact ⟨hxy,hf,H.cross a ⟨i,mem_univ _⟩ ⟨j,mem_univ _⟩ hf hs hx,
    H.cross a ⟨j,mem_univ _⟩ ⟨i,mem_univ _⟩ hf.symm hs.symm hx.symm⟩

def tape (hc : Colors L w p univ col) : Account L w d p (b+K+2) (costBits k Q T S*T) where
  report := message H col
  bound := bounded H col
  agree a i j _ _ := agrees H hc a i j

end

theorem account (H : Messages.Cheap L n K b t) (he : w.length + span d p = n)
    (hd : ∀ i : Name d, entry w p i i ∉ Prefix.sat.language) :
    Nonempty (Account L w d p (b+K+2) t) := by
  obtain ⟨⟨u,hu⟩,k,Q,hQ,M,T,S,hh,hb⟩ := H
  have hc : Colors L w p univ (fun i : Name d => u (entry w p i i)) :=
    fun i _ j _ => hu _ ⟨(Frame.length _ _ _ _).trans he,hd i⟩
      _ ⟨(Frame.length _ _ _ _).trans he,hd j⟩
  let C := tape (hh.presentation he hd univ) hc
  exact ⟨C.report,fun i => (C.bound i).trans hb,C.agree⟩

end QGCT.Consistency.Stack
