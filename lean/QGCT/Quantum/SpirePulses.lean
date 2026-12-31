module

public import QGCT.Quantum.SpireMuted

/-!
# Ordering disjoint tests behind the suppressed gate
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x y z : BitString n} {g h q v : Fin C.size}
    {w : Wire n C.size} {S : Finset (Fin n)} {e : ℕ} {f : Form (Wire n C.size)}
    {L : Finset (Fin C.size)} {r : Fin C.size}

open scoped Classical

variable {f' : Fin n → Fin C.size}

def Pulses (D : Frame C A π) (k : ℕ) (f : Fin n → Fin C.size) (S : Finset (Fin n)) :=
  ∀ i ∈ S, Nonempty (D.Return k i (f i))

namespace Pulses

variable (a : D.Pulses k f' S)

include a

lemma sub : S ⊆ D.active := fun _ h => (a _ h).some.active

lemma cost (hp : D.Bound P) (i) (hi : i ∈ S) :
    (D.rails i).card ≤ 3*(k*P) := (a _ hi).some.fee hp

lemma price : S.card ≤ 12*(S.image f').card := by
  let Q := S.image f'
  let B := Q.filter fun q => (D.exits q).card ≤ 2
  let L := Q ∪ B.biUnion D.exits
  have hfan (q) (hq : q ∈ B) : (D.exits q).card ≤ 2 := (mem_filter.mp hq).2
  have hB : B.card ≤ Q.card := card_le_card (filter_subset _ _)
  have hl : L.card ≤ 3*Q.card :=
    (card_union_le _ _).trans (by have := Scope.Masking.Anchors.union_cost hfan;omega)
  have he : S ⊆ D.near L := by
    intro i hi
    let e := (a i hi).some
    obtain ⟨q,hq⟩ := e.follows
    have hu : q ∈ L := by
      rcases mem_insert.mp (e.followed hq) with rfl|h
      · exact mem_union_left _ (mem_image_of_mem _ hi)
      rcases e.fan with h₁|h₁
      · exact mem_union_left _ ((mem_singleton.mp (h₁ hq)).symm ▸ mem_image_of_mem _ hi)
      rcases e.crown with he|⟨_,he⟩
      · exact mem_union_left _ (((mem_singleton.mp h).trans he).symm ▸ mem_image_of_mem _ hi)
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ hi,h₁⟩,(mem_singleton.mp h).symm ▸ he.left⟩)
    have ht : e.first ∈ D.readers (.input i) := by rw [e.all];simp
    exact D.near_gate hu (feeds hq) (mem_filter.mp ht).2
  have h := (card_le_card he).trans (D.near_card L)
  change _ ≤ 12*Q.card
  omega

lemma still (px : π x) (py : π y) (hv : Varies x y S)
    (hx : ∀ j ∈ S, Fixed x D.z (D.rails j))
    (v : D.Return k i q) (ht : ∀ j ∈ S, q < f' j) :
    sig C v.block x = sig C v.block y := by
  have he {g h} (hg : g ∈ D.marks S) (hh : h ∈ D.exits g) : q < h := by
    obtain ⟨j,hj,hr⟩ := mem_biUnion.mp hg
    exact (ht _ hj).trans_le ((a _ hj).some.follows_after hr hh)
  by_contra h
  have hs := (D.prior _ _ (feeds v.core.left)).1
  have hn : v.block ∉ D.marks S := fun e => (he e v.core.left).false
  obtain ⟨r,h₁,h₂,_,h₃⟩ := first_outside a.sub (le_refl (D.marks S)) px py hv hx hs hn h
  obtain ⟨w,hw,h₄⟩ := h₃.resolve_left h₂
  exact (he hw h₄).not_ge (h₁.trans (exit_lt v.core.left).le)

end Pulses

end QGCT.Quantum.Residual.Frame
