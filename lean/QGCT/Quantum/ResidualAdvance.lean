module

public import QGCT.Quantum.ResidualChange

/-!
# Charging at least seven operations per two assigned inputs
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

lemma mass_discard (h : D.Dead Z) : (D.discard h).mass ⊆ D.mass \ Z := by
  intro g hg
  obtain ⟨ht,hn⟩ := mem_filter.mp hg
  change g ∈ D.live \ Z at ht
  change ¬ Light (D.erased Z g) at hn
  rw [erased,ite_eq_left ht] at hn
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp ht).1,hn⟩,(mem_sdiff.mp ht).2⟩

lemma standard_discard (h : D.Dead Z) (hs : D.standard) : (D.discard h).standard := by
  intro g
  change Ordinary (D.erased Z g)
  rw [erased]
  split
  · exact hs g
  exact .pass _

lemma aligned_discard (h : D.Dead Z) (hs : D.aligned) : (D.discard h).aligned := by
  intro g
  change D.importPins Z g ⊆ A
  refine union_subset (hs g) ?_
  intro i hi
  obtain ⟨w,_,hw⟩ := mem_biUnion.mp hi
  cases w with
  | input => exact (notMem_empty _ hw).elim
  | gate q =>
    rw [extra] at hw
    split at hw
    · exact hs q hw
    exact (notMem_empty _ hw).elim

def growth (K P : ℕ) := 12*P+2+K*(12*P+2)

structure Advances (D F : Frame C A π) (K P : ℕ) : Prop where
  standard : F.standard
  aligned : F.aligned
  bounded : F.bounded (K*2)
  bound : F.Bound (growth K P)
  live : F.live ⊆ D.live
  active : F.active ⊆ D.active
  price : 2*F.mass.card+7*D.active.card ≤ 2*D.mass.card+7*F.active.card

theorem Batch.advance (h : D.Batch P X Y Z H z) (ho : D.standard) (ha : D.aligned)
    (hk : D.bounded K) (hp : D.Bound P) (ht : 2 ≤ K) :
    ∃ F, D.Advances F K P ∧ F.mass.card+H.card ≤ D.mass.card := by
  let _ : Nonempty (Form (Wire n C.size)) := ⟨.pass (.fixed false)⟩
  choose! R Q f hu using h.edits
  let a : D.Change P X Y Z H z R Q f := ⟨h,hu⟩
  let F := a.apply.discard a.unused
  have h₁ : F.mass.card+H.card ≤ D.mass.card := by
    rw [← card_sdiff_add_card_eq_card (h.paid.trans h.charged)]
    exact Nat.add_le_add_right (card_le_card ((mass_discard a.unused).trans a.budget)) _
  have h₂ : F.active.card+X.card = D.active.card := card_sdiff_add_card_eq_card h.active
  refine ⟨F,⟨standard_discard a.unused (a.standard ho),aligned_discard a.unused (a.aligned ha),
    a.apply.discard_bounded a.unused (a.bounded hk ht),
    a.apply.discard_bound a.unused (a.bounded hk ht) (a.bound hp),
    sdiff_subset,sdiff_subset,?_⟩,h₁⟩
  have := h.gain
  omega

end Frame

end QGCT.Quantum.Residual
