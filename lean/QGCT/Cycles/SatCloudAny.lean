module

public import QGCT.Cycles.SatCloudSlots

/-!
# An arbitrary absent bit interaction forces an exponential cloud

Any two interior raw positions with five bits of spacing can be
selected in advance. If the two Boolean differences never interact,
the same-color class contains a large disjoint family.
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


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Positions
open Control.Square

variable {i j : ℕ}

theorem independent_color (h : Independent f n i j) {x : Word} (hx : x.length = n)
    (hi : toggle x i ∉ sat.language) (hj : toggle x j ∉ sat.language)
    (hd : toggle (toggle x i) j ∉ sat.language) : NegativeColor f n (f x) := by
  by_contra he
  have hh (y : Word) (hy : y.length = n) (hn : y ∉ sat.language) : f y = (!f x) :=
    Bool.eq_not_of_ne fun hf => he ⟨y,hy,hn,hf⟩
  have ht := h x hx
  rw [hh _ (by rw [toggle_length,toggle_length,hx]) hd,
    hh _ (by rw [toggle_length,hx]) hi,hh _ (by rw [toggle_length,hx]) hj] at ht
  cases ha : f x <;> rw [ha] at ht <;> exact absurd ht (by decide)

theorem missing_cloud (hi : 5 ≤ i) (hj : i+5 ≤ j) (hn : j+5 ≤ n)
    (hr : r+1 ≤ 2^b) (hs : 3*((r+1)*(8*b+19)+5) ≤ n)
    (h : Independent f n i j) : Nonempty (Cloud f n (2^r)) := by
  obtain ⟨S⟩ := available hi hj hn hs
  apply (S.separated hr).mono_cloud
  intro z
  obtain ⟨ha,hb,hc⟩ := S.dark hr z
  exact independent_color h (S.length hr z) ha hb hc

theorem Cap.required (h : Cap f n t) (hi : 5 ≤ i) (hj : i+5 ≤ j) (hn : j+5 ≤ n)
    (hr : r+1 ≤ 2^b) (hs : 3*((r+1)*(8*b+19)+5) ≤ n) (ht : t < 2^r) :
    ¬ Independent f n i j := by
  intro he
  obtain ⟨C⟩ := missing_cloud hi hj hn hr hs he
  exact ht.not_ge (h _ C)

end Positions

end Suffix

end CloudGeometry

end QGCT.Cycles
