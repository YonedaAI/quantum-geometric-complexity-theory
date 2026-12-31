module

public import QGCT.Quantum.ResidualBatch

/-!
# Realizing a simultaneous family of local edits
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

variable {R Q : Fin C.size → Finset (Fin n)}
    {f : Fin C.size → Form (Wire n C.size)}

structure Change (D : Frame C A π) (P : ℕ) (X : Finset (Fin n))
    (Y Z H : Finset (Fin C.size)) (z : BitString n)
    (R Q : Fin C.size → Finset (Fin n)) (f : Fin C.size → Form (Wire n C.size)) : Prop
    extends D.Batch P X Y Z H z where
  valid : ∀ g ∈ Y \ Z, D.Edit P X Y Z H z g (R g) (Q g) (f g)

namespace Change

variable (a : D.Change P X Y Z H z R Q f)

def adjust (X : Finset (Fin n)) (x z : BitString n) : BitString n :=
  fun i => if i ∈ X then z i else x i

include a

lemma unchanged (hx : Fixed x (adjust X D.z z) (D.context g)) :
    Fixed x D.z (D.context g) := by
  intro i hi
  exact (hx _ hi).trans (ite_eq_right (fun h => disjoint_left.mp (D.free _) hi (a.active h)))

def apply (a : D.Change P X Y Z H z R Q f) : Frame C A π where
  active := D.active \ X
  sub := sdiff_subset.trans D.sub
  live := D.live
  out := D.out
  output := D.output
  keep := D.keep
  z := adjust X D.z z
  context g := if g ∈ Y \ Z then R g ∪ Q g else D.context g
  free g := by
    split
    · rename_i hg
      obtain ⟨hr,_,hq,_⟩ := a.valid _ hg
      exact disjoint_left.mpr fun i hi h =>
        (mem_union.mp hi).elim (fun h' => (mem_sdiff.mp (hr h')).2 (mem_sdiff.mp h).1)
          (fun h' => (mem_sdiff.mp h).2 (hq h'))
    exact (D.free g).mono_right sdiff_subset
  form g := if g ∈ Y \ Z then f g else D.form g
  prior g p := by
    split
    · rename_i hg
      obtain ⟨_,_,_,_,_,_,h,_⟩ := a.valid _ hg
      exact fun hp => ⟨(h _ hp).1,(h _ hp).2.1⟩
    exact D.prior g p
  hard g := by
    split
    · rename_i hg
      exact fun _ => D.mass_live (a.charged (mem_sdiff.mp hg).1)
    exact D.hard g
  explain g hg x px := by
    by_cases h : g ∈ Y \ Z
    · rw [ite_eq_left h,ite_eq_left h]
      obtain ⟨hr,_,hq,_,_,_,_,hv⟩ := a.valid _ h
      intro hx
      apply hv x px
      · exact fun _ hi => (hx _ (mem_union_left _ hi)).trans
          (ite_eq_right (fun e => (mem_sdiff.mp (hr hi)).2 (a.active e)))
      exact fun _ hi => (hx _ (mem_union_right _ hi)).trans (ite_eq_left (hq hi))
    rw [ite_eq_right h,ite_eq_right h]
    exact fun hx => D.explain _ hg _ px (a.unchanged hx)
  cause g := if g ∈ Y \ Z then (f g).deps else D.cause g
  earlier g p := by
    split
    · rename_i hg
      obtain ⟨_,_,_,_,_,_,h,_⟩ := a.valid _ hg
      exact fun hp => ⟨(h _ hp).1,(h _ hp).2.1⟩
    exact D.earlier g p
  covers g := by
    split
    · exact le_rfl
    exact D.covers g
  inactive g hg x y px py hv := by
    have ht : g ∉ Y \ Z := fun h => hg (D.mass_live (a.charged (mem_sdiff.mp h).1))
    rw [ite_eq_right ht,ite_eq_right ht]
    have hvar : Varies x y D.active := fun _ hi => hv _ (fun e => hi (mem_sdiff.mp e).1)
    exact fun hx => D.inactive _ hg _ _ px py hvar (a.unchanged hx)

lemma bound (hp : D.Bound P) : a.apply.Bound (12*P+2) := by
  intro g
  change (if g ∈ Y \ Z then R g ∪ Q g else D.context g).card ≤ _
  split
  · rename_i hg
    obtain ⟨_,hr,_,hq,_⟩ := a.valid _ hg
    exact (card_union_le _ _).trans (Nat.add_le_add hr hq)
  exact (hp g).trans (by omega)

lemma bounded (hk : D.bounded K) (h : 2 ≤ K) : a.apply.bounded K := by
  intro g
  change (if g ∈ Y \ Z then (f g).deps else D.cause g).card ≤ _
  split
  · exact (f g).card_deps.trans h
  exact hk g

lemma aligned (h : D.aligned) : a.apply.aligned := by
  intro g
  change (if g ∈ Y \ Z then R g ∪ Q g else D.context g) ⊆ _
  split
  · rename_i hg
    obtain ⟨hr,_,hq,_⟩ := a.valid _ hg
    exact union_subset (hr.trans sdiff_subset) (hq.trans (a.active.trans D.sub))
  exact h g

lemma standard (h : D.standard) : a.apply.standard := by
  intro g
  change Ordinary (if g ∈ Y \ Z then f g else D.form g)
  split
  · rename_i hg
    obtain ⟨_,_,_,_,ho,_⟩ := a.valid _ hg
    exact ho
  exact h g

lemma unused : a.apply.Dead Z := by
  refine ⟨a.dead.trans (a.paid.trans (a.charged.trans D.mass_live)),?_,a.out⟩
  intro q hq g hg
  change Wire.gate q ∉ (if g ∈ Y \ Z then f g else D.form g).deps
  split
  · rename_i he
    obtain ⟨_,_,_,_,_,_,hu,_⟩ := a.valid _ he
    exact fun h => (hu _ h).2.2.1 hq
  rename_i hn
  exact fun h => hn (a.closes _ hq (mem_filter.mpr ⟨hg,h⟩))

lemma budget : a.apply.mass \ Z ⊆ D.mass \ H := by
  intro g hg
  obtain ⟨hg,hz⟩ := mem_sdiff.mp hg
  obtain ⟨hl,hf⟩ := mem_filter.mp hg
  change ¬ Light (if g ∈ Y \ Z then f g else D.form g) at hf
  split at hf
  · rename_i he
    obtain ⟨_,_,_,_,_,hp,_⟩ := a.valid _ he
    exact mem_sdiff.mpr ⟨a.charged (mem_sdiff.mp he).1,fun h => hf (hp h)⟩
  rename_i hn
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hl,hf⟩,fun h => hn (mem_sdiff.mpr ⟨a.paid h,hz⟩)⟩

end Change

end Frame

end QGCT.Quantum.Residual
