module

public import QGCT.Gap.TourMask

/-!
# A one-arc deletion and a Hall obstruction

After deletion, all predecessors of the selected successor
set would have to lie among the already processed vertices.
There is one more selected successor than such vertices.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Tour

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics Hamilton
open QGCT.Gap.Slices.Cut.Cover

variable {m k : ℕ} {C : Fin m → Fin k} {H S A : Finset (Fin m)}
  {u v i j a : Fin m} {g : Fin k} {t : Fin m → Fin m} {σ : Equiv.Perm (Fin m)}

variable {M : Mask m} {d : Bool} {x : BitString (m*m)} {e : Fin (m*m)}

theorem Routing.present (p : Supply C H u v t) (h : Routing C H univ u v t σ)
    (hc : Clear C (insert u H) M) (he : M (slot d u v) = none) :
    test M (picture d σ) = true := by
  refine (test_iff d).mpr ⟨σ,h.cycle,fun i => ?_⟩
  have hh : M (slot d i (σ i)) = none := by
    by_cases hi : i = u
    · rwa [hi,h.pivot]
    exact by_contra fun he => (hc.slot he).1 (h.locality p hi (hc.slot he).2)
  rw [fill_none hh,picture_slot,decide_eq_true rfl]

theorem Routing.outside (p : Supply C H u v t) (h : Routing C H univ u v t σ)
    (hv : v ∉ H) (hne : u ≠ v) (hi : i ∈ insert u H) :
    σ i ∉ insert u H := by
  rcases mem_insert.mp hi with rfl|hi
  · rw [h.pivot]; simp [hv,hne.symm]
  rw [h.assigned _ hi]
  simp [(p.fresh _ hi).1,(p.fresh _ hi).2.1]

theorem Routing.predecessor (p : Supply C H u v t) (h : Routing C H univ u v t σ)
    (hc : Clear C (insert u H) M) (he : M (slot d u v) = none)
    (hz : ∀ i ∈ H, M (slot d u (t i)) ≠ some true)
    (hv : v ∉ H) (hne : u ≠ v) (hi : i ∈ insert u H)
    (hj : fill M (Function.update (picture d σ) (slot d u v) false) (slot d j (σ i)) = true) :
    j ∈ H := by
  by_contra hn
  have hm : M (slot d j (σ i)) ≠ some true := by
    by_cases hju : j = u
    · subst j
      rcases mem_insert.mp hi with h'|hi
      · rw [h',h.pivot,he]; simp
      rw [h.assigned _ hi]; exact hz i hi
    rw [hc.free (by simp [hju,hn]) (h.outside p hv hne hi) d]
    simp
  have hh := fill_true hj hm
  by_cases eq : slot d j (σ i) = slot d u v
  · rw [eq,Function.update_self] at hh; contradiction
  rw [Function.update_of_ne eq,picture_slot,decide_eq_true_eq] at hh
  have hji : j = i := σ.injective hh
  have hiu : i = u := (mem_insert.mp hi).resolve_right (hji ▸ hn)
  exact eq (slot_eq.mpr ⟨hji.trans hiu,by rw [hiu,h.pivot]⟩)

theorem Routing.essential (p : Supply C H u v t) (h : Routing C H univ u v t σ)
    (hc : Clear C (insert u H) M) (he : M (slot d u v) = none)
    (hz : ∀ i ∈ H, M (slot d u (t i)) ≠ some true)
    (hu : u ∉ H) (hv : v ∉ H) (hne : u ≠ v) :
    Uses (test M) (slot d u v) := by
  refine ⟨picture d σ,?_⟩
  rw [h.present p hc he,picture_slot,decide_eq_true h.pivot,Bool.not_true]
  intro hah
  obtain ⟨τ,_,ht⟩ := (test_iff d).mp hah
  have hh : Set.MapsTo (τ.symm ∘ σ) (insert u H : Finset _) H := by
    intro i hi
    apply h.predecessor p hc he hz hv hne hi
    simpa using ht (τ.symm (σ i))
  have hh' := card_le_card_of_injOn _ hh (τ.symm.injective.comp σ.injective).injOn
  rw [card_insert_of_notMem hu] at hh'
  omega

end QGCT.Gap.Slices.Cut.Tour
