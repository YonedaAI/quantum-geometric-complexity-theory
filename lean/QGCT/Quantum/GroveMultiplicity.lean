module

public import QGCT.Quantum.GroveBonus

/-!
# Each site lies in at most three candidate payments

The reader pairs and internal sites are private to each component.
A reserved exterior payment identifies its owner by its single gate
argument. An advanced payment has at most two such arguments.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Grove

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))


open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

open QGCT.Quantum.Tripod (inner open_layer Preset Redundant)
open QGCT.Quantum.Basin (block peaks links piece_sub connected joined
  separate unique same in_layer not_reserved Leaf Owner Core leaves owners rows
  mem_leaves mem_owners rows_core rows_direct leaves_rows)

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}
variable (ht : 2*(k+1)^t+2 < m)

def claims (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (g : Fin C.size) :=
  (terminals A k t).filter fun y => g ∈ core A k t y ∨ Bonus A k t y g

lemma core_mem (e : g ∈ core A k t y) : Core A k t y g :=
  (mem_union.mp e).elim Basin.rows_core Or.inl

include f

lemma transfer_unique (hy : y ∈ terminals A k t)
    (ey : Transfer A k t y r g) (ez : Transfer A k t z r g) : y = z := by
  obtain ⟨_,a⟩ := Reclaim.arm f (reserved_user hy ey.1)
  exact Tripod.one_parent a.reads ey.1 ez.1

lemma bonus_count {S : Finset (Fin C.size)} (hs : S ⊆ terminals A k t)
    (hb : ∀ y ∈ S, Bonus A k t y g) : S.card ≤ 2 := by
  by_cases h : S.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp h]
  let : Nonempty (Fin C.size) := ⟨g⟩
  choose! r hr using hb
  have hinj : Set.InjOn r ↑S :=
    fun y hy z hz e => transfer_unique f (hs hy) (hr y hy) (e.symm ▸ hr z hz)
  by_cases hg : g ∈ reserved A
  · have hu (y) (hy : y ∈ S) : r y = g := by
      rcases (hr y hy).2 with ⟨_,e⟩|⟨h,e⟩
      · exact e.symm
      exact (nonreserved f h e hg).elim
    exact (card_le_one.mpr fun x hx y hy => hinj hx hy
      ((hu x hx).trans (hu y hy).symm)).trans (by decide)
  have hm (y) (hy : y ∈ S) : r y ∈ slots C (reserved A) g := by
    have hs' := reserved_user (hs hy) (hr y hy).1
    rcases (hr y hy).2 with ⟨_,e⟩|⟨_,e⟩
    · exact (hg (e.symm ▸ hs')).elim
    exact mem_filter.mpr ⟨hs',e⟩
  exact (card_le_card_of_injOn r hm hinj).trans (slot_bound _ _)

include hc ht in
theorem multiplicity (g : Fin C.size) : (claims A k t g).card ≤ 3 := by
  let S := claims A k t g
  have hs : S ⊆ terminals A k t := filter_subset _ _
  let X := S.filter fun y => g ∈ core A k t y
  have h : X.card ≤ 1 := by
    exact card_le_one.mpr fun y hy z hz =>
      core_unique f hc ht (hs (mem_filter.mp hy).1) (hs (mem_filter.mp hz).1)
        (core_mem (mem_filter.mp hy).2) (core_mem (mem_filter.mp hz).2)
  have h' : (S \ X).card ≤ 2 := by
    refine bonus_count (g:=g) f (sdiff_subset.trans hs) ?_
    intro y hy
    obtain ⟨hy,n⟩ := mem_sdiff.mp hy
    exact (mem_filter.mp hy).2.resolve_left (fun h => n (mem_filter.mpr ⟨hy,h⟩))
  have he : (S \ X).card + X.card = S.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  change S.card ≤ _
  omega

end QGCT.Quantum.Grove
