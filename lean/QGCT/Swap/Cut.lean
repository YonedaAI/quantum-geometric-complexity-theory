module

public import QGCT.Swap.Polarity

/-!
# Cancelling one raw coordinate in a score difference
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Swap

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
open QGCT.Consistency.Width (Regular Aligned Step Adjacent Breach Calibrated)
open QGCT.Triples (Window At)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}
local notation "liftName" => QGCT.Triples.address

open PolynomialPanel
open Triples.Front (startBits bits_length)
variable {g : Word → ℝ}

def branch (i : ℕ) (x : Word) : Word := startBits i ++ x.drop 24

theorem branch_length (hn : 24 ≤ n) (i : ℕ) (hx : x.length = n) : (branch i x).length = n := by
  rw [branch,List.length_append,bits_length,List.length_drop,hx]
  omega

theorem branch_after {j : ℕ} (hj : 24 ≤ j) (i : ℕ) (x : Word) : (branch i x)[j]? = x[j]? := by
  rw [branch,List.getElem?_append_right (by rwa [bits_length]),bits_length,
    List.getElem?_drop,Nat.add_sub_of_le hj]

theorem branch_before {j : ℕ} (hj : j < 24) (i : ℕ) (x : Word) :
    (branch i x)[j]? = (startBits i)[j]? :=
  List.getElem?_append_left (by rwa [bits_length])

theorem inner (hn : 24 ≤ n) (S : Finset (Fin n))
    (he : ∀ x y : Word, x.length = n → y.length = n →
      (∀ i ∈ S, x[i.val]? = y[i.val]?) → g x = g y)
    (hx : x.length = n) (hy : y.length = n)
    (hs : ∀ i ∈ S, 24 ≤ i.val → x[i.val]? = y[i.val]?) (j : ℕ) :
    g (branch j x) = g (branch j y) := by
  apply he _ _ (branch_length hn _ hx) (branch_length hn _ hy)
  intro i hi
  rcases lt_or_ge i.val 24 with ha|ha
  · rw [branch_before ha,branch_before ha]
  rw [branch_after ha,branch_after ha,hs _ hi ha]

theorem restrict (hn : 24 ≤ n) (i : ℕ) (h : Low n k g) : Low n k (fun x => g (branch i x)) := by
  obtain ⟨m,G,hr,hs⟩ := h
  refine ⟨m,fun j x => G j (branch i x),fun j => ?_,fun x hx => hs _ (branch_length hn _ hx)⟩
  obtain ⟨S,hS,he⟩ := hr j
  exact ⟨S,hS,fun x y hx hy ha => inner hn _ he hx hy (fun i hi _ => ha i hi) i⟩

theorem cut (hn : 24 ≤ n) (i j : ℕ) (h : Low n k g) :
    Low n (k-1) (fun x => g (branch i x) - g (branch j x)) := by
  obtain ⟨m,G,hr,hs⟩ := h
  refine ⟨m,fun a x => G a (branch i x) - G a (branch j x),fun a => ?_,fun x hx => ?_⟩
  · obtain ⟨S,hS,he⟩ := hr a
    by_cases hu : ∃ u ∈ S, u.val < 24
    · obtain ⟨u,hu,hl⟩ := hu
      refine ⟨S.erase u,by rw [card_erase_of_mem hu];omega,fun x y hx hy ht => ?_⟩
      have hh : ∀ v ∈ S, 24 ≤ v.val → x[v.val]? = y[v.val]? :=
        fun v h hv => ht v (mem_erase.mpr ⟨by rintro rfl;omega,h⟩)
      exact congrArg₂ (· - ·) (inner hn _ he hx hy hh i) (inner hn _ he hx hy hh j)
    push Not at hu
    have hz (x : Word) (hx : x.length = n) : G a (branch i x) - G a (branch j x) = 0 := by
      apply sub_eq_zero.mpr
      refine he _ _ (branch_length hn _ hx) (branch_length hn _ hx) (fun v hv => ?_)
      rw [branch_after (hu _ hv),branch_after (hu _ hv)]
    exact ⟨∅,by simp,fun x y hx hy _ => (hz x hx).trans (hz y hy).symm⟩
  simp only [hs _ (branch_length hn i hx),hs _ (branch_length hn j hx),sum_sub_distrib]
end QGCT.Swap
