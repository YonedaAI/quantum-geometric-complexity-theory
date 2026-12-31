module

public import QGCT.Consistency.CrossRead

/-!
# Bounds only at unsatisfiable inputs

The preprocessor may diverge on positive inputs. If it does halt
there its output must agree with the reported label. The limits
on time, work cells, reported length and number of distinct reports
are all imposed on the negative side alone.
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


variable {L : Word → Word} {w : Word} {R : Finset (Name d)}

def negative (n : ℕ) (x : Word) := x.length = n ∧ x ∉ Prefix.sat.language

structure Probe (M : MultiTapeTM k Bool Q) (L : Word → Word) (n K T S : ℕ) : Prop where
  run : ∀ x, negative n x → M.ComputesInTimeAndSpace x (L x) T S
  short : ∀ x, negative n x → (L x).length ≤ K
  consistent : ∀ x : Word, x.length = n → ∀ y, M.Computes x y → L x = y

def Numbered (L : Word → Word) (n b : ℕ) :=
  ∃ u : Word → BitString b, ∀ x, negative n x → ∀ y, negative n y → u x = u y → L x = L y

def Cheap (L : Word → Word) (n K b t : ℕ) :=
  Numbered L n b ∧ ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : MultiTapeTM k Bool Q) (T S : ℕ),
    Probe M L n K T S ∧ costBits k Q T S*T ≤ t

def output (G : Word → BitString K) (x : Word) := List.ofFn (G x)

theorem numbered (G : Word → BitString K) (n : ℕ) : Numbered (output G) n K :=
  ⟨G,fun _ _ _ _ h => congrArg List.ofFn h⟩

theorem reported (H : ∀ x : Word, x.length = n → M.ComputesInTimeAndSpace x (output G x) T S) :
    Probe M (output G) n K T S := by
  refine ⟨fun x hx => H x hx.1,fun x _ => ?_,fun x hx _ h => (H x hx).1.unique h⟩
  simp [output]

theorem Probe.cheap [Finite Q] (H : Probe M (output G) n K T S) :
    Cheap (output G) n K K (costBits k Q T S*T) :=
  ⟨numbered G n,k,Q,inferInstance,M,T,S,H,le_rfl⟩

theorem Probe.presentation (H : Probe M L n K T S) (he : w.length + span d p = n)
    (hd : ∀ i : Name d, entry w p i i ∉ Prefix.sat.language) (R : Finset (Name d)) :
    Presentation M L w p R K T S :=
  ⟨fun i _ => H.run _ ⟨(Frame.length _ _ _ _).trans he,hd i⟩,
    fun i _ => H.short _ ⟨(Frame.length _ _ _ _).trans he,hd i⟩,
    fun i _ j _ => H.consistent _ ((Frame.length _ _ i j).trans he)⟩

theorem Cheap.sparse (H : Cheap L n K b t) (he : w.length + span d p = n)
    (hd : ∀ i : Name d, entry w p i i ∉ Prefix.sat.language) (hv : Separates L w p R)
    (ht : t < 8*(h*(h-1))) : R.card < 2^(h+(b+K)) := by
  obtain ⟨⟨u,hu⟩,k,Q,hQ,M,T,S,hh,hb⟩ := H
  have hc : Colors L w p R (fun i => u (entry w p i i)) :=
    fun i _ j _ => hu _ ⟨(Frame.length _ _ _ _).trans he,hd i⟩
      _ ⟨(Frame.length _ _ _ _).trans he,hd j⟩
  exact lt_of_not_ge (fun hr => ht.not_ge
    (((hh.presentation he hd R).product hv hc hr).trans hb))

theorem Cheap.pair (H : Cheap L n K b t) (he : w.length + span d p = n)
    (hd : ∀ i : Name d, entry w p i i ∉ Prefix.sat.language)
    (ht : t < 8*(h*(h-1))) (hr : 2^(h+(b+K)) ≤ R.card) :
    ∃ i ∈ R, ∃ j ∈ R, i ≠ j ∧ L (entry w p i j) = L (entry w p j j) ∧
      L (entry w p j i) = L (entry w p i i) := by
  by_contra hn
  exact hr.not_gt (H.sparse he hd
    (fun i hi j hj hu hv => of_not_not fun hij => hn ⟨i,hi,j,hj,hij,hu,hv⟩) ht)

end QGCT.Consistency.Messages
