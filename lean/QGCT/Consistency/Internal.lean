module

public import QGCT.Consistency.Tag

/-!
# All four joint corners before restriction

Move neither the tag nor any data coordinate. Instead use two
different kinds of raw fragments according to the gap. Both
constructions stay entirely inside the given tag class.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Fragment

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


variable {tag : BitString r}

theorem near (h : Decodes f n e (Locks.code tag)) (hd : Small (j-i))
    (hi : extent r+118 ≤ i) (hl : i < j) (hj : j+37 ≤ n) :
    Reads f n i j := by
  obtain ⟨x,y,z,σ,c,hp⟩ := hd
  have hx := hp.1
  have hy := hp.2.1
  have hz := hp.2.2.1
  obtain ⟨l,h₁,gl⟩ := blank (m := i-extent r-84-x.length) (by omega)
  obtain ⟨w,h₂,gw⟩ := blank (m := n-j-1-z.length) (by omega)
  apply parity (x := encCNF (fix σ) ++ l ++ x) (y := y) (z := z ++ w) (b := c) h
  · rw [List.length_append,List.length_append,fix_size]
    omega
  · omega
  · rw [List.length_append]
    omega
  intro a b
  let q := fill x y z a b
  have hh : Plain q (fun τ => CNF.eval τ (raw q) = true) :=
    ⟨_,closed (hp.2.2.2 a b).1,fun _ => Iff.rfl⟩
  have hu : Plain (fill (encCNF (fix σ) ++ l ++ x) y (z ++ w) a b)
      (fun τ => Agrees τ σ ∧ (a ^^ b) = c) := by
    have ht := (((fixed σ).append gl).append hh).append gw
    have he' : (encCNF (fix σ) ++ l ++ q ++ w) =
        fill (encCNF (fix σ) ++ l ++ x) y (z ++ w) a b := by simp [fill,q]
    rw [he'] at ht
    apply ht.congr
    intro τ
    simp only [and_true]
    exact and_congr_right fun he => hp.eval a b τ he
  exact pinned _ hu (fun _ ht => ht.2) (fun h => ⟨σ,fun _ h' => ⟨h',h⟩⟩)

theorem distant (h : Decodes f n e (Locks.code tag)) (hd : Long (j-i))
    (hi : extent r+118 ≤ i) (hl : i < j) (hj : j+37 ≤ n) :
    Reads f n i j := by
  obtain ⟨y,P,hg,hP,hy⟩ := long hd
  obtain ⟨l,h₁,gl⟩ := blank (m := i-extent r-7) (by omega)
  obtain ⟨w,h₂,gw⟩ := blank (m := n-j-2) (by omega)
  apply parity (x := l ++ head) (y := y ++ head) (z := tail 0 ++ w) (b := false) h
  · rw [List.length_append,head_length]
    omega
  · rw [List.length_append,head_length]
    omega
  · rw [List.length_append,tail_length]
    omega
  intro a b
  have hu : Plain (fill (l ++ head) (y ++ head) (tail 0 ++ w) a b)
      (fun τ => (τ 0 = a ∧ P τ) ∧ τ 0 = b) := by
    simpa only [fill,List.append_assoc,List.cons_append,true_and,and_true] using
      (((Plain.append gl (hy a)).append (first_bit 0 b)).append gw)
  apply pinned _ hu
  · rintro τ ⟨⟨ha,_⟩,hb⟩
    simp [←ha,←hb]
  intro hab
  have he : a = b := by cases a <;> cases b <;> simp_all
  let σ : Assignment := fun i => if i = 0 then a else false
  exact ⟨σ,fun τ ht => ⟨⟨ht 0 (by decide),hP τ (ht 1 (by decide))⟩,(ht 0 (by decide)).trans he⟩⟩

theorem internal (h : Decodes f n e (Locks.code tag)) (hi : extent r+118 ≤ i)
    (hl : i < j) (hj : j+37 ≤ n) : Reads f n i j := by
  by_cases hd : Long (j-i)
  · exact distant h hd hi hl hj
  unfold Long at hd
  exact near h (Window.small (by omega) (by omega)) hi hl hj

end QGCT.Consistency.Fragment
