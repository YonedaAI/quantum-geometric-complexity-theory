module

public import QGCT.Catalog.Saturation

/-!
# Packing words into a Boolean pool catalog

A request may consist of any sequence of `d` functions from a family.
If all those requests fit, a maximal catalog index plus `d` addresses within
its pool encode the full word. For functions distinct from all projections
only the gate addresses count.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

variable {ι : Type*} [Fintype ι] {F : ι → BooleanFunction m} {d q : ℕ}

theorem word_count (A : Peak m r → Pool m) (ha : ∀ P, (A P).ncard ≤ q)
    (hf : Function.Injective F)
    (hw : ∀ w : Fin d → ι, ∃ P, ∀ j, F (w j) ∈ A P) :
    Fintype.card ι ^ d ≤ Fintype.card (Peak m r) * q ^ d := by
  have he (P : Peak m r) : Fintype.card (A P) ≤ q := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact ha _
  let E (P : Peak m r) (f : A P) := (Fintype.equivFin (A P) f).castLE (he P)
  have hE (P : Peak m r) : Function.Injective (E P) := by
    intro a b hab
    have hc := congrArg Fin.val hab
    exact (Fintype.equivFin (A P)).injective (Fin.ext hc)
  choose P hP using hw
  let L (w : Fin d → ι) := (P w, fun j => E (P w) ⟨F (w j), hP w j⟩)
  have hinj : Function.Injective L := by
    intro w v h
    obtain ⟨hp, hv⟩ := Prod.mk.inj h
    funext j
    apply hf
    have heq := congrFun hv j
    let a : A (P w) := ⟨F (w j),hP w j⟩
    let b : A (P v) := ⟨F (v j),hP v j⟩
    have he' (U V : Peak m r) (e : U = V) (x : A U) (y : A V)
        (hc : E U x = E V y) : x.val = y.val := by
      subst V
      exact congrArg Subtype.val (hE U hc)
    exact he' _ _ hp a b heq
  simpa only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective L hinj

omit [Fintype ι] in
theorem word_cost {S : Pool m} (h : ∀ i, Synthesis interpretation S {F i} 1)
    (w : Fin d → ι) : poolCost (Set.range (F ∘ w)) ≤ poolCost S + d := by
  have hs := Synthesis.family (F ∘ w) (fun _ => 1) (fun j => h (w j))
  obtain ⟨p,hp⟩ := poolCost_spec S
  obtain ⟨_,u,hu,_,hU⟩ := hs _ p hp
  exact (poolCost_le u hU).trans (by simpa using hu)

theorem word_lower {S : Pool m} (hf : Function.Injective F)
    (h : ∀ i, Synthesis interpretation S {F i} 1)
    (hd : poolCost S + d ≤ r) :
    Fintype.card ι ^ d ≤ Fintype.card (Peak m r) * (m + r) ^ d := by
  apply word_count (fun P : Peak m r => P.val)
    (fun P => (Peak.card P).le.trans (min_le_left _ _)) hf
  intro w
  obtain ⟨P,hP⟩ := (peaks_exact _ _ _).mp ((word_cost h w).trans hd)
  exact ⟨P,fun j => hP ⟨j,rfl⟩⟩

theorem gate_word_lower {S : Pool m} (hf : Function.Injective F)
    (hn : ∀ i, F i ∉ inputs m) (h : ∀ i, Synthesis interpretation S {F i} 1)
    (hd : poolCost S + d ≤ r) :
    Fintype.card ι ^ d ≤ Fintype.card (Peak m r) * r ^ d := by
  apply word_count (fun P : Peak m r => P.val \ inputs m) _ hf
  · intro w
    obtain ⟨P,hP⟩ := (peaks_exact _ _ _).mp ((word_cost h w).trans hd)
    exact ⟨P,fun j => ⟨hP ⟨j,rfl⟩, hn _⟩⟩
  intro P
  rw [Set.ncard_sdiff (Peak.inputs_subset P),Peak.card,inputs_card]
  omega

end QGCT.Catalog
