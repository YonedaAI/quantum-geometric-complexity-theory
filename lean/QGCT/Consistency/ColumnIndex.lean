module

public import QGCT.Consistency.ColumnMenu

/-!
# Actual indexed answers after an arbitrary free output decoder

A single cheap negative-side preprocessor cannot support a correct
completion. The full-input resource hypothesis concerns the
negative inputs of one length only.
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


open Cslib.Complexity.UniformDiagonalization

variable {E : Finset Word} {s : ℕ} {L : Word → Word} {D : Word → Bool} {f : Word → Bool}

theorem Cheap.columns (H : Cheap L n K b t)
    (hf : ∀ x : Word, x.length = n → x ∉ E → f x = D (L x))
    (hn : 315 ≤ n) (hb : 32*t < (n-299-16*(s+r+b+K))^2) :
    ∃ d p, Frame.Scene n d p ∧
      ∃ V : Finset (Name d), 2^d+2^s ≤ 2^(d-r)+E.card+V.card ∧
        ∀ l ∈ V, Flaws f E p (2^s) l := by
  let A (_ : Unit) := L
  obtain ⟨d,p,hs,V,hv,hh⟩ := simultaneous (A := A) (s := s) (r := r)
    (fun _ => H) E hn (c := 0) (by simp) (by simpa using hb)
  refine ⟨d,p,hs,V,by simpa using hv,?_⟩
  intro l hl
  obtain ⟨hp,hr⟩ := hh l hl
  exact hr _ (select (a := ()) (D := D) (hp.1 l _ (by simp [block]))
    (fun i => hf _ (hs.sizes i l).1))

theorem Cheap.single (H : Cheap L n K b t)
    (hf : ∀ x : Word, x.length = n → f x = D (L x))
    (hn : 315 ≤ n) (hb : 32*t < (n-299-16*(b+K))^2) :
    ∃ x y z, Defect f n x y z := by
  obtain ⟨d,p,hs,V,hv,hh⟩ := H.columns (E := ∅) (s := 0) (r := 0) (f := f) (D := D)
    (fun x hx _ => hf x hx) hn (by simpa using hb)
  simp at hv
  obtain ⟨l,hl⟩ := hv
  obtain ⟨i,hi⟩ := (hh _ hl).one (Nat.two_pow_pos _)
  obtain ⟨x,y,z,h,_⟩ := hs.defect hi
  exact ⟨x,y,z,h⟩

theorem Probe.bound [Finite Q] (H : Probe M L n K T S) (hc : Numbered L n b)
    (hf : ∀ x : Word, x.length = n → (D (L x) = true ↔ x ∈ Prefix.sat.language))
    (hn : 315 ≤ n) : (n-299-16*(b+K))^2 ≤ 32*(costBits k Q T S*T) := by
  by_contra! hb
  obtain ⟨d,p,hs⟩ := Frame.every_length hn
  obtain ⟨hd,ht⟩ := hs.threshold hb
  have he : top.length+span d p = n := by rw [top_size,hs.placed]
  have ha (i : Name d) : entry top p i i ∉ Prefix.sat.language :=
    fun h => (top_correct p hs.wide i i).mp h rfl
  have H' : Cheap L n K b (costBits k Q T S*T) :=
    ⟨hc,k,Q,inferInstance,M,T,S,H,le_rfl⟩
  obtain ⟨i,_,j,_,hne,heq,_⟩ := H'.pair he ha ht (R := univ)
    (by simp [Name,Nat.sub_add_cancel hd.le])
  have hy := (hf _ (hs.sizes i j).1).mpr ((top_correct p hs.wide i j).mpr hne)
  exact ha j ((hf _ (hs.sizes j j).1).mp ((congrArg D heq).symm.trans hy))

theorem indexed (a : ℕ) [Finite Q] (H : Probe M L n K T S) (hc : Numbered L n b)
    (hf : ∀ x : Word, x.length = n → pIndexed (a,x) = D (L x))
    (hn : 315 ≤ n) (hb : 32*(costBits k Q T S*T) < (n-299-16*(b+K))^2) :
    ∃ x y z, Defect (fun x => pIndexed (a,x)) n x y z :=
  Cheap.single ⟨hc,k,Q,inferInstance,M,T,S,H,le_rfl⟩ hf hn hb

theorem indexed_many (a : ℕ) [Finite Q] (H : Probe M L n K T S) (hc : Numbered L n b)
    (hf : ∀ x : Word, x.length = n → x ∉ E → pIndexed (a,x) = D (L x))
    (hn : 315 ≤ n) (hb : 32*(costBits k Q T S*T) < (n-299-16*(s+r+b+K))^2) :
    ∃ d p, Frame.Scene n d p ∧
      ∃ V : Finset (Name d), 2^d+2^s ≤ 2^(d-r)+E.card+V.card ∧
        ∀ l ∈ V, Flaws (fun x => pIndexed (a,x)) E p (2^s) l :=
  Cheap.columns ⟨hc,k,Q,inferInstance,M,T,S,H,le_rfl⟩ hf hn hb

end QGCT.Consistency.Messages
