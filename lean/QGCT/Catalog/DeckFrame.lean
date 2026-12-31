module

public import QGCT.Catalog.DeckPairs

/-!
# Coding the pair selectors on the unused input positions

Use distinct nonempty subsets of the reserve as codes. The only cost
of this bookkeeping in the arity is a logarithmic number of positions.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Deck

variable {I : Type} {A B : Pool m}

variable {n : ℕ} (e : Fin n ↪ Fin m)

abbrev Names (e : Fin n ↪ Fin m) := ↥((reserveBits e).powerset.erase ∅)

theorem names_card : Fintype.card (Names e) = 2^(m-n)-1 := by
  rw [Fintype.card_coe,Finset.card_erase_of_mem (by simp),Finset.card_powerset,reserve_card]

def address (hc : n.choose 2 < 2^(m-n)) : Pair n ↪ Names e :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [pair_count,names_card]
    omega))

def frame (hc : n.choose 2 < 2^(m-n)) : Frame m (Pair n) where
  sel := select e
  start _ := ∅
  ready a _ h := (select_ready e a).mono h.input
  reserve := ↑(reserveBits e)
  code a := ↑(address e hc a).val
  reserved a := Finset.coe_subset.mpr
    (Finset.mem_powerset.mp (Finset.mem_erase.mp (address e hc a).property).2)
  active a := Finset.coe_nonempty.mpr
    (Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp (address e hc a).property).1)
  separate := fun _ _ h => (address e hc).injective (Subtype.ext (Finset.coe_injective h))
  stable a x y h := select_congr e (fun _ hi => h _ (bars_active _ hi))
  mix := by
    intro a z hne b c w
    obtain ⟨x,hx,hz,hw⟩ := realize e hne b c w
    refine ⟨x,hx,hz,fun i hi => hw i ?_⟩
    exact fun hu => (Finset.mem_union.mp hu).elim
      (fun h => bars_active _ h hi) (fun h => bars_active _ h hi)

theorem frame_separate (hc : n.choose 2 < 2^(m-n)) : Separate (frame e hc) :=
  separate_of_start _ (fun _ _ _ _ h => h.elim)

theorem frame_sel (hc : n.choose 2 < 2^(m-n)) (a : Pair n) :
    (frame e hc).sel a = select e a := rfl

theorem active_image {a z : Pair n} {u : Fin m} (hu : u ∈ axes e a z) :
    ∃ i, e i = u := by
  rcases Finset.mem_union.mp hu with h|h <;>
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h <;> exact ⟨i,rfl⟩

theorem axes_preserve (a z : Pair n) {x y : BitString m}
    (h : ∀ i ∈ axes e a z, x i = y i) :
    select e a x = select e a y ∧ select e z x = select e z y :=
  ⟨select_congr e (fun i hi => h i (Finset.mem_union_left _ hi)),
    select_congr e (fun i hi => h i (Finset.mem_union_right _ hi))⟩

/-- Four prescribed active positions suffice to describe a joint
selector event. -/
def Robust (f : BooleanFunction m) :=
  ∀ U : Finset (Fin m), U.card ≤ 4 → ∀ w : BitString m,
    ∃ x : BitString m, (∀ u ∈ U, x u = w u) ∧ f x = true

theorem spread_of_robust (hc : n.choose 2 < 2^(m-n)) {f : BooleanFunction m}
    (h : Robust f) : Spread (frame e hc) f := by
  intro a z hne b c
  obtain ⟨w,hb,hc',_⟩ := realize e hne b c (fun _ => false)
  obtain ⟨x,hx,hf⟩ := h _ (axes_size e a z) w
  obtain ⟨u,v⟩ := axes_preserve e a z hx
  exact ⟨x,u.trans hb,v.trans hc',hf⟩

theorem spread_of_avoiding (hc : n.choose 2 < 2^(m-n)) {f : BooleanFunction m}
    {U : Finset (Fin m)} {w : BitString m} (ha : ∀ i, e i ∉ U)
    (h : ∀ x : BitString m, (∀ u ∈ U, x u = w u) → f x = false) :
    Spread (frame e hc) (fun x => !f x) := by
  intro a z hne b c
  obtain ⟨x,hx,hz,hw⟩ := realize e hne b c w
  have he : f x = false := h x (fun u hu => hw u (by
    intro ht
    obtain ⟨i,rfl⟩ := active_image e ht
    exact ha i hu))
  exact ⟨x,hx,hz,by simp [he]⟩

end Deck

end QGCT.Catalog
