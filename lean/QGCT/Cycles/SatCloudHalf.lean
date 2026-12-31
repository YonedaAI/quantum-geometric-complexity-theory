module

public import QGCT.Cycles.SatCloudParser

/-!
# Sharp support degree on unrestricted SAT

At every length n ≥ 2 the minimum exact order of a nonzero function
supported on the positive slice is floor(n/2), with values in any
nontrivial abelian group. This is one-sided support, without requiring
positivity on every satisfiable instance.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


open QGCT.Deletion (formula parse clause lit)
variable {A : Type*} [AddCommGroup A]

def fullPairs (x : Word) := ∀ i : ℕ, 2*i+1 < x.length → x[2*i]? = some true

theorem full_tail {x : Word} {a b : Bool} (h : fullPairs (a::b::x)) :
    a = true ∧ fullPairs x := by
  refine ⟨by simpa using h 0 (by simp),fun i hi => ?_⟩
  have he := h (i+1) (by simp only [List.length_cons];omega)
  rw [show 2*(i+1) = 2*i+1+1 by omega] at he
  exact he

theorem full_drop (x : Word) (h : fullPairs x) : dropDelimited x = [] := by
  match x with
  | [] => rfl
  | [b] => cases b <;> rfl
  | a::b::x =>
    obtain ⟨rfl,hh⟩ := full_tail h
    exact full_drop x hh

theorem full_positive (x : Word) (hn : 2 ≤ x.length) (h : fullPairs x) :
    x ∈ sat.language := by
  have hd := full_drop x h
  have hu : undelimit x ≠ [] := by
    match x with
    | [] => simp at hn
    | [b] => simp at hn
    | a::b::x =>
      obtain ⟨rfl,_⟩ := full_tail h
      simp
  have hx : x ≠ [] := fun e => by simp [e] at hn
  let l := lit (undelimit (undelimit x))
  let t := (frames (dropDelimited (undelimit x))).map lit
  have he : formula x = [l::t] := by
    rw [parse,frames_of_ne_nil hx,hd,frames_nil,List.map_cons,List.map_nil,clause,
      frames_of_ne_nil hu,List.map_cons]
  rw [sat_language]
  change formula x ∈ SAT
  rw [he,mem_SAT]
  refine ⟨fun _ => l.2,?_⟩
  simp [Clause.eval,Literal.eval]

def evenPositions (n : ℕ) : Finset (Fin n) :=
  (univ : Finset (Fin (n/2))).image fun i => ⟨2*i.val,by omega⟩

theorem full_iff {x : Word} (hx : x.length = n) :
    fullPairs x ↔ ∀ i ∈ evenPositions n, x[i.val]? = some true := by
  constructor
  · intro h i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact h j.val (by omega)
  intro h i hi
  let j : Fin (n/2) := ⟨i,by omega⟩
  exact h _ (mem_image_of_mem _ (mem_univ j))

def fullSignal (c : A) (x : Word) := if fullPairs x then c else 0

theorem full_local (n : ℕ) (c : A) : Local n (n/2) (fullSignal c) := by
  refine ⟨evenPositions n,card_image_le.trans (by simp),fun x y hx hy he => ?_⟩
  have hh : fullPairs x ↔ fullPairs y := by
    rw [full_iff hx,full_iff hy]
    exact forall_congr' fun i => forall_congr' fun hi => by rw [he i hi]
  simp only [fullSignal,hh]

theorem full_nonzero (n : ℕ) {c : A} (hc : c ≠ 0) :
    fullSignal c (List.replicate n true) ≠ 0 := by
  have h : fullPairs (List.replicate n true) := by
    intro i hi
    rw [List.getElem?_eq_getElem (by omega),List.getElem_replicate]
  simpa only [fullSignal,ite_eq_left h] using hc

theorem support_degree_iff (A : Type*) [AddCommGroup A] [Nontrivial A] (hn : 2 ≤ n) :
    (∃ g : Word → A, Low n k g ∧
      (∀ x : Word, x.length = n → g x ≠ 0 → x ∈ sat.language) ∧
      ∃ x : Word, x.length = n ∧ g x ≠ 0) ↔ n/2 ≤ k := by
  constructor
  · rintro ⟨g,hg,hs,x,hx,he⟩
    exact le_of_not_gt (fun hk => he (sat_vanish A n hg hk hs x hx))
  intro hk
  obtain ⟨c,hc⟩ := exists_ne (0 : A)
  refine ⟨_,(Low.local_term (full_local n c)).mono hk,fun x hx he => ?_,
    _,List.length_replicate,full_nonzero n hc⟩
  by_cases h : fullPairs x
  · exact full_positive x (by omega) h
  exact False.elim (he (ite_eq_right h))


end CloudGeometry

end QGCT.Cycles
