module

public import QGCT.Quantum.TideDefault

/-!
# Protecting the former pins while resetting the companion bits
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Tower

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon Equiv Equiv.Perm

variable {m k t d l : ℕ} {J : Type} {D E X W B H F : Finset (Fin m)}
    {p u v q : Fin m} {L S T : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool} {i j : Fin (m*m)}
    {z x y : BitString (m*m)}
    {π : BitString (m*m) → Prop} {μ : Fin (m*m) → Fin (m*m)}
    {M : Fin (m*m) → Finset (Fin (m*m))} {U : Fin (m*m) → Finset (Fin m)}

open scoped Classical

namespace PairedDevice

variable {A : Device D X p ∅ S read}
variable (a : PairedDevice A H W L M μ z)
include a

omit a in
lemma back_arc (hi : i ∈ arcInputs m) : back i ∈ arcInputs m ∧ i ≠ back i := by
  obtain ⟨⟨u,w⟩,rfl⟩ := (finProdFinEquiv : Arc m ≃ _).surjective i
  have ne : u ≠ w := by intro e;subst w;exact loop_not_arc u hi
  change back (edge u w) ∈ arcInputs m ∧ edge u w ≠ back (edge u w)
  rw [back_edge]
  simp [arcInputs,edge,ne,Ne.symm ne]

lemma adjust (hf : ∀ i ∈ L, Disjoint (M i) (loops F)) (R : Marks F l)
    (s : J) (hE : E ⊆ X)
    (hv : Varies x (prime S μ (packet A W F y s (R.neutral z))) (flexibleSet E H (F \ R.pool))) :
    packet A W F y s x = x ∧
      (Fixed x z (internal H \ loops F) → ∀ i ∈ S, Fixed x z (M i)) ∧
      ∀ i ∈ eligible H, Fixed x z (R.flags i) → i ∈ internal (R.region E H) := by
  let b := packet A W F y s (R.neutral z)
  let w := mix (S.image μ) b x
  have hw : Varies w b (flexibleSet E H (F \ R.pool)) := by
    intro j hj
    by_cases h : j ∈ S.image μ
    · exact ite_eq_left h
    exact (ite_eq_right h).trans ((hv _ hj).trans (dite_eq_right (fun e => h (mem_image.mpr e))))
  have same (j) (hj : j ∉ S.image μ) : w j = x j := ite_eq_right hj
  refine ⟨?_,?_,?_⟩
  · have eq : packet A W F y s w = w :=
      packet_base s a.pending.common hE a.pending.apart sdiff_subset hw
    funext j
    by_cases h : j ∈ S.image μ
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact a.pass hi s
    exact (input_packet s (same j h).symm).trans ((congrFun eq j).trans (same j h))
  · intro hx i hi
    have h₀ : Fixed w z (internal H \ loops F) := by
      intro j hj
      refine (same _ ?_).trans (hx _ hj)
      intro he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact a.off (F:=F) hE hi (mem_union_left _ (internal_mono subset_union_right
        (mem_sdiff.mp hj).1))
    have h₁ (j) (hj : j ∈ L.filter fun i => μ i ∈ eligible H) :
        Disjoint (alternatives μ M j) (loops F) := by
      have h := (mem_filter.mp hj).1
      apply disjoint_left.mpr
      intro e he ho
      rcases mem_insert.mp he with rfl|he
      · exact disjoint_left.mp loop_free ho (a.arcs (mem_image_of_mem _ h))
      rcases mem_insert.mp he with rfl|he
      · exact disjoint_left.mp loop_free ho (back_arc (a.arcs_pivot h)).1
      exact disjoint_left.mp (hf _ h) he ho
    have h₂ (j) (hj : j ∈ L.filter fun i => μ i ∈ eligible H) :
        j ∉ alternatives μ M j := by
      have h := (mem_filter.mp hj).1
      intro he
      rcases mem_insert.mp he with he|he
      · exact disjoint_left.mp a.apart h (mem_image.mpr ⟨_,h,he.symm⟩)
      exact (mem_insert.mp he).elim (back_arc (a.arcs_pivot h)).2 (a.clean _ h)
    have ht := packet_guard s R a.pending h₁ h₂ hE hw h₀ hi
    exact fun j hj => (same _ (fun he => disjoint_left.mp (a.guard _ (a.sub hi)) hj
      (image_mono _ a.sub he))).symm.trans (ht _ (mem_insert_of_mem (mem_insert_of_mem hj)))
  intro i hi hh
  refine R.enabled z s hi ?_ hw
  intro j hj
  exact (same _ (fun he => disjoint_left.mp loop_free (R.owned _ hj)
    (a.arcs (image_mono _ a.sub he)))).trans (hh _ hj)

end PairedDevice

end QGCT.Quantum.Residual.Tower
