module

public import QGCT.Consistency.Tallies

/-!
# The runs on the negative diagonal already pay the lower bound

Each output word may have length at most K on the diagonal. A
separate b-bit label identifies the final outputs there. At mixed
inputs it suffices that any halting run agrees with the stated
output. No time, space, length or termination bound is needed
for those mixed inputs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Messages

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {x y z : Word}

open QGCT.Catalog.Split QGCT.Consistency.Frame QGCT.Consistency.Locks

variable {K h r t T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {G : Word → BitString K}


variable {w : Word} {R : Finset (Name d)} {L : Word → Word} {col : Name d → BitString b}
  {out out' : Word}

theorem Valid.recovers {c c' : ℕ}
    {V : Fin c → WorkOutputSnap k Bool Q} {W : Fin c' → WorkOutputSnap k Bool Q}
    (H : Valid V out K S) (D : Valid W out' K S) (he : out = out')
    (hl : cursor K (progress V) = cursor K (progress W)) (hh : H.log = D.log) :
    List.ofFn V = List.ofFn W := by
  subst out'
  exact H.equal D hl hh

structure Presentation (M : MultiTapeTM k Bool Q) (L : Word → Word) (w : Word)
    (p : ℕ) (R : Finset (Name d)) (K T S : ℕ) : Prop where
  run : ∀ i ∈ R, M.ComputesInTimeAndSpace (entry w p i i) (L (entry w p i i)) T S
  short : ∀ i ∈ R, (L (entry w p i i)).length ≤ K
  consistent : ∀ i ∈ R, ∀ j ∈ R, ∀ y, M.Computes (entry w p i j) y → L (entry w p i j) = y

def Separates (L : Word → Word) (w : Word) (p : ℕ) (R : Finset (Name d)) :=
  ∀ i ∈ R, ∀ j ∈ R, L (entry w p i j) = L (entry w p j j) →
    L (entry w p j i) = L (entry w p i i) → i = j

def Colors (L : Word → Word) (w : Word) (p : ℕ) (R : Finset (Name d))
    (col : Name d → BitString b) :=
  ∀ i ∈ R, ∀ j ∈ R, col i = col j → L (entry w p i i) = L (entry w p j j)

variable (H : Presentation M L w p R K T S)

include H in
theorem Presentation.cross (a : Position d) (i j : ↥R)
    (he : L (entry w p i.val i.val) = L (entry w p j.val j.val))
    (hu : side a i.val = side a j.val)
    (hc : crossingSeq M (entry w p i.val i.val) T (mark w p a) =
      crossingSeq M (entry w p j.val j.val) T (mark w p a)) :
    L (entry w p i.val j.val) = L (entry w p j.val j.val) := by
  obtain ⟨h₁,h₂⟩ := (H.run _ i.property).runFrom_of_le le_rfl
  obtain ⟨h₃,h₄⟩ := (H.run _ j.property).runFrom_of_le le_rfl
  have hx := cutAndPaste_computes M ((Frame.length w p i.val i.val).trans
    (Frame.length w p j.val j.val).symm) (bounds w p a).1
    (by rw [Frame.length]; exact (bounds w p a).2) h₁ (h₂.trans he) h₃ h₄ hc
  rw [Frame.splice w p hu] at hx
  exact H.consistent _ i.property _ j.property _ hx

def Presentation.log (a : Position d) (i : ↥R) : List (Symbol k Q T S) :=
  (valid (H.run _ i.property) (H.short _ i.property) (mark w p a)).log

def Presentation.hint (col : Name d → BitString b) (a : Position d) (i : ↥R) :
    BitString (b+K) := Fin.append (col i.val) (cursor K
      (progress (shots M (entry w p i.val i.val) T (mark w p a))))

theorem Presentation.identifies (hv : Separates L w p R) (hl : Colors L w p R col)
    (a : Position d) :
    Function.Injective fun i : ↥R => (side a i.val,
      Presentation.hint (K := K) (M := M) (T := T) (w := w) (p := p) col a i,H.log a i) := by
  intro i j hu
  obtain ⟨hs,hg⟩ := Prod.mk.inj hu
  obtain ⟨hi,hj⟩ := Prod.mk.inj hg
  obtain ⟨hc,hk⟩ := append_inj hi
  have he := hl _ i.property _ j.property hc
  have hx := Valid.recovers (valid (H.run _ i.property) (H.short _ i.property) (mark w p a))
    (valid (H.run _ j.property) (H.short _ j.property) (mark w p a)) he hk hj
  rw [shots_eq,shots_eq] at hx
  exact Subtype.ext (hv _ i.property _ j.property (H.cross a i j he hs hx)
    (H.cross a j i he.symm hs.symm hx.symm))

theorem Presentation.steps (i : ↥R) :
    (∑ a : Position d, (H.log a i).length) ≤ T := by
  have hh := sum_crossingCount_le_moveStepCount M (entry w p i.val i.val) T
    (univ.image (@mark d w p))
  rw [sum_image (injective w p).injOn] at hh
  simpa only [log,Valid.length] using hh.trans (moveStepCount_le _ _ _)

include H in
theorem Presentation.product [Finite Q] (hv : Separates L w p R) (hl : Colors L w p R col)
    (hs : 2^(h+(b+K)) ≤ R.card) : 8*(h*(h-1)) ≤ costBits k Q T S*T :=
  charge hs (H.identifies hv hl) H.steps

end QGCT.Consistency.Messages
