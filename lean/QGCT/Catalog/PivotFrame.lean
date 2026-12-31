module

public import QGCT.Catalog.PivotStart

/-!
# Disjointness of the parity libraries including their starting wires

A level set of a temporary wire is free on every reserve bit.
It either meets both halves of any other selector, or is contained
in a single half of its own selector. Neither option can be a
regular label of a different owner.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Pivot

variable {n : ℕ}

theorem index_count (n : ℕ) : Fintype.card (Index n) = n^2 := by
  rw [Fintype.card_prod,Fintype.card_fin,pow_two]

variable (e : Fin (n+1) ↪ Fin m) (hc : n^2 < 2^(m-(n+1)))

include hc in
def address : Index n ↪ Deck.Names e := by
  exact Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [index_count,Deck.names_card]
    omega))

include hc in
def frame : Deck.Frame m (Index n) where
  sel := sel e
  start := start e
  ready := ready e
  reserve := ↑(Deck.reserveBits e)
  code a := ↑(address e hc a).val
  reserved a := Finset.coe_subset.mpr
    (Finset.mem_powerset.mp (Finset.mem_erase.mp (address e hc a).property).2)
  active a := Finset.coe_nonempty.mpr
    (Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp (address e hc a).property).1)
  separate := fun _ _ h => (address e hc).injective (Subtype.ext (Finset.coe_injective h))
  stable a x y h := by
    have hu : extract e x = extract e y := funext (fun i => h _ (active e i.succ))
    unfold sel
    rw [hu,h _ (active e 0)]
  mix hne := mix e hne

variable {a z : Index n} {f : BooleanFunction m}

theorem wire_fixed (s : Stage) (v : Bool)
    (h : ∀ x, f x = true ↔ wire e a s x = v) :
    Deck.fixed (frame e hc) f ≠ (frame e hc).code z := by
  intro he
  obtain ⟨i,hi⟩ := (frame e hc).active z
  rw [← he] at hi
  obtain ⟨hr,b,hb⟩ := hi
  obtain ⟨u,t,hu⟩ := pattern_surj s v
  obtain ⟨y,hy⟩ := raw_surj a u
  have hn := hb (place e y t (fun _ => !b)) ((h _).mpr (by simpa [wire,hy] using hu))
  rw [place_reserve e y t _ hr] at hn
  simp at hn

theorem wire_label (hne : a ≠ z) (s : Stage) (v : Bool)
    (h : ∀ x, f x = true ↔ wire e a s x = v) :
    ¬ Deck.Label (frame e hc) z f := by
  rintro ⟨⟨b,hb⟩,hr|hf⟩
  · have ha (y : BitString n) (t : Bool) (h' : pattern s (raw a y) t = v) :
        (raw z y ^^ t) = b := by
      have hx := hb (place e y t (fun _ => false)) ((h _).mpr (by simpa [wire] using h'))
      change sel e z _ = b at hx
      simpa [sel] using hx
    rcases pattern_fiber s v with ⟨u,hu⟩|⟨t,ht⟩|hu
    · obtain ⟨y,hy⟩ := raw_surj a u
      have he := ha y (raw z y ^^ (!b)) (by rw [hy]; exact hu _)
      simp at he
    · obtain ⟨y,hy⟩ := raw_surj z ((!b) ^^ t)
      have he := ha y t (ht _)
      simp [hy] at he
    exact Deck.rich_half (frame e hc) hne.symm hr (b := false)
      (fun x hx => hu _ _ ((h x).mp hx))
  exact wire_fixed e hc s v h hf

theorem frame_separate : Deck.Separate (frame e hc) := by
  apply Deck.separate_of_start
  intro a z hne f hf h
  change f ∈ start e a at hf
  obtain ⟨s,rfl⟩ := hf
  rcases h with (hi|hu|hu)|⟨j,hj⟩
  · exact hi
  · exact (wire_label e hc hne s true (fun _ => Iff.rfl) hu).elim
  · exact (wire_label e hc hne s false
      (f := fun x => !wire e a s x) (fun _ => by simp) hu).elim
  exact (wire_separate e hne s j hj.symm).elim

end Pivot

end QGCT.Catalog
