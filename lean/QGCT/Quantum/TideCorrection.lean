module

public import QGCT.Quantum.TidePacked

/-!
# Solving all control equations by chronological induction
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k e P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {w : Wire n C.size} {c : Bool}
    {Y H U V B F : Finset (Fin C.size)} {S T R : Finset (Fin n)}

open scoped Classical


namespace PairedCut

variable {J : Finset (D.PairedCut k e)} {a b : D.PairedCut k e}

private lemma frozen (ha : a ∈ J) (hx : Fixed x D.z a.pins)
    (hy : Varies x y (pivots J)) (hz : Varies y z (mates J))
    (hp : ∀ w, Varies y w (mates J) → π w) (r : Bool)
    (hg : g ∈ D.live) (hle : g ≤ a.source) :
    sig C g z = sig C g (Function.update z a.mate r) := by
  have hm : a.mate ∈ mates J := mem_image_of_mem _ ha
  have hu : Varies z (Function.update z a.mate r) {a.mate} :=
    fun _ h => (Function.update_of_ne (by simpa using h) _ _).symm
  have hu' : Varies y (Function.update z a.mate r) (mates J) :=
    fun i hi => (hz _ hi).trans (hu _ (fun h => hi ((mem_singleton.mp h).symm ▸ hm)))
  have hd := screenPins_move hx raw_active (combined hy hz)
  by_contra hn
  obtain ⟨j,hj,q,hq,hle',_⟩ := D.earliestOn (hp z hz) (hp _ hu')
    (singleton_subset_iff.mpr (a.active a.mate_mem)) hu
    (fun _ h => screenPins_lock hd ((mem_singleton.mp h).symm ▸ a.mate_mem)) hg hn
  rw [mem_singleton.mp hj] at hq
  exact (a.early hq).not_ge (hle'.trans hle)

/-- The update at one control has no effect on any source already treated,
even when its exterior reader feeds a later region. -/
theorem Packed.correct (p : Packed J) (hx : ∀ a ∈ J, Fixed x D.z a.pins)
    (hy : Varies x y (pivots J)) (hp : ∀ w, Varies y w (mates J) → π w) :
    ∃ z, Varies y z (mates J) ∧ ∀ a ∈ J, a.Correct x z := by
  suffices ∀ L ⊆ J, ∃ z, Varies y z (mates J) ∧ ∀ a ∈ L, a.Correct x z from
    this J (Subset.rfl)
  intro L
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    intro hs
    rcases eq_empty_or_nonempty L with rfl|hn
    · exact ⟨y,fun _ _ => rfl,by simp⟩
    obtain ⟨a,ha,hmax⟩ := exists_max_image L source hn
    obtain ⟨z,hz,hc⟩ := ih _ (erase_ssubset ha) ((erase_subset _ _).trans hs)
    let z' := Function.update z a.mate (a.remedy x z)
    refine ⟨z',?_,?_⟩
    · intro j hj
      have hne : j ≠ a.mate := fun h => hj (h.symm ▸ mem_image_of_mem _ (hs ha))
      exact (hz j hj).trans (Function.update_of_ne hne _ _).symm
    intro b hb
    have ht : sig C b.source z = sig C b.source z' :=
      frozen (hs ha) (hx _ (hs ha)) hy hz hp _ b.source_live (hmax _ hb)
    unfold Correct remedy
    rw [← ht]
    by_cases he : b = a
    · subst b
      exact Function.update_self _ _ _
    have hne : b.mate ≠ a.mate := fun h =>
      he (p.label_unique (hs hb) (hs ha) b.mate_mem (h.symm ▸ a.mate_mem))
    exact (Function.update_of_ne hne _ _).trans (hc _ (mem_erase.mpr ⟨he,hb⟩))

end PairedCut

end QGCT.Quantum.Residual.Frame
