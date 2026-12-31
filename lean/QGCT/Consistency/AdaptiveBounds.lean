module

public import QGCT.Consistency.Adaptive

/-!
# Canonical clause-deletion failures for adaptive full-input stages

The cost parameter is additive along an adaptive path. The width
parameter charges two bits per call in addition to its output
length and the number of bits identifying negative labels. The
outer menu and its final decoders can still be chosen by suffix.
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


open Cslib.Complexity.UniformDiagonalization

variable {u c s : ℕ} {L : Word → Word} {f : Word → Bool} {D : Word → Bool}
  {I : Type*} [Fintype I] {A : I → Word → Word} {E : Finset Word}

theorem threshold (H : Frame.Scene n d p) (hb : 32*t < (n-283-16*c)^2) :
    c < d ∧ t < 8*((d-c)*(d-c+1)) := by
  have hd := H.dense
  have hi : c < d := by
    by_contra! h
    rw [show n-283-16*c = 0 by omega] at hb
    simp at hb
  refine ⟨hi,Nat.lt_of_mul_lt_mul_left (a := 32) ?_⟩
  apply hb.trans_le
  calc
    _ ≤ (16*(d-c))^2 := Nat.pow_le_pow_left (by omega) _
    _ = 32*(8*((d-c)*(d-c))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.le_succ _)))

theorem simultaneous (H : ∀ a, Adaptive n (A a) b u t) (E : Finset Word)
    (hn : 315 ≤ n) (hi : Fintype.card I ≤ 2^c)
    (hb : 32*t < (n-283-16*(c+s+r+u))^2) :
    ∃ d p, Frame.Scene n d p ∧
      ∃ V : Finset (Name d), 2^d+2^(c+s) ≤ 2^(d-r)+E.card+V.card ∧
        ∀ l ∈ V, Plentiful A E p (2^s) l ∧
          ∀ f, Reads A E p l f → Flaws f E p (2^s) l := by
  obtain ⟨d,p,hs⟩ := Frame.every_length hn
  obtain ⟨hw,ht⟩ := threshold hs hb
  have he : top.length+span d p = n := by rw [top_size,hs.placed]
  have hd (i : Name d) : entry top p i i ∉ Prefix.sat.language :=
    fun h => (top_correct p hs.wide i i).mp h rfl
  have hc (a : I) := (H a).ceiling he hd ht
  obtain ⟨V,hv,h⟩ := numerous (s := s) (r := r) hc E hi (by omega)
  exact ⟨d,p,hs,V,hv,fun l hl => ⟨h l hl,fun _ hf => (h l hl).flaws hs.wide hf⟩⟩

theorem Adaptive.columns (H : Adaptive n L b u t)
    (hf : ∀ x : Word, x.length = n → x ∉ E → f x = D (L x))
    (hn : 315 ≤ n) (hb : 32*t < (n-283-16*(s+r+u))^2) :
    ∃ d p, Frame.Scene n d p ∧
      ∃ V : Finset (Name d), 2^d+2^s ≤ 2^(d-r)+E.card+V.card ∧
        ∀ l ∈ V, Flaws f E p (2^s) l := by
  let A (_ : Unit) := L
  obtain ⟨d,p,hs,V,hv,hh⟩ := simultaneous (A := A) (s := s) (r := r)
    (fun _ => H) E hn (c := 0) (by simp) (by simpa using hb)
  refine ⟨d,p,hs,V,by simpa using hv,?_⟩
  intro l hl
  obtain ⟨hp,hr⟩ := hh l hl
  exact hr _ (Messages.select (a := ()) (D := D) (hp.1 l _ (by simp [block]))
    (fun i => hf _ (hs.sizes i l).1))

theorem Adaptive.single (H : Adaptive n L b u t)
    (hf : ∀ x : Word, x.length = n → f x = D (L x))
    (hn : 315 ≤ n) (hb : 32*t < (n-283-16*u)^2) :
    ∃ x y z, Defect f n x y z := by
  obtain ⟨d,p,hs,V,hv,hh⟩ := H.columns (E := ∅) (s := 0) (r := 0) (f := f) (D := D)
    (fun x hx _ => hf x hx) hn (by simpa using hb)
  simp at hv
  obtain ⟨l,hl⟩ := hv
  obtain ⟨i,hi⟩ := (hh _ hl).one (Nat.two_pow_pos _)
  obtain ⟨x,y,z,h,_⟩ := hs.defect hi
  exact ⟨x,y,z,h⟩

theorem Adaptive.bound (H : Adaptive n L b u t)
    (hf : ∀ x : Word, x.length = n → (D (L x) = true ↔ x ∈ Prefix.sat.language))
    (hn : 315 ≤ n) : (n-283-16*u)^2 ≤ 32*t := by
  by_contra! hb
  obtain ⟨d,p,hs⟩ := Frame.every_length hn
  obtain ⟨hd,ht⟩ := threshold hs hb
  have he : top.length+span d p = n := by rw [top_size,hs.placed]
  have ha (i : Name d) : entry top p i i ∉ Prefix.sat.language :=
    fun h => (top_correct p hs.wide i i).mp h rfl
  have hh : Separates L top p (univ : Finset (Name d)) := by
    intro i _ j _ h _
    by_contra hne
    have hy := (hf _ (hs.sizes i j).1).mpr ((top_correct p hs.wide i j).mpr hne)
    exact ha j ((hf _ (hs.sizes j j).1).mp ((congrArg D h).symm.trans hy))
  have hu := H.ceiling he ha ht _ hh
  simp [Name,Nat.sub_add_cancel hd.le] at hu

theorem indexed (a : ℕ) (H : Adaptive n L b u t)
    (hf : ∀ x : Word, x.length = n → pIndexed (a,x) = D (L x))
    (hn : 315 ≤ n) (hb : 32*t < (n-283-16*u)^2) :
    ∃ x y z, Defect (fun w => pIndexed (a,w)) n x y z :=
  H.single hf hn hb

end QGCT.Consistency.Stack
