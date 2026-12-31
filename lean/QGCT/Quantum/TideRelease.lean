module

public import QGCT.Quantum.TideSend

/-!
# Retiring all early controls with four savings each
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

open QGCT.Quantum.Residual.Tower
open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon

variable {m K k e t l : ℕ} {C : Circuit signature (m*m) 1}
    {π : BitString (m*m) → Prop} {i j : Fin (m*m)} {x y z : BitString (m*m)}
    {H F : Finset (Fin m)} {D : Frame C (allowed F) π} {g h q : Fin C.size}
    {a b : D.PairedCut k e} {L M T : Finset (D.PairedCut k e)}

open scoped Classical

namespace PairedCut

variable {μ : Fin (m*m) → Fin (m*m)} {N : Fin (m*m) → Finset (Fin (m*m))}


theorem Packed.release (p : Packed T) (R : Marks F l) (hH : H.card ≤ t)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (ho : D.standard) (ha : D.aligned) (hb : D.Bound K) (hk : D.bounded K)
    (hs : D.active ⊆ arcInputs m)
    (he : ∀ a ∈ T, a.labels ⊆ eligible H)
    (hn : ∀ a ∈ T, Packed (insert a L)) (prep : Prepared L μ N)
    (ht : ∀ a ∈ T, ∀ b ∈ L, a.stamp < b.stamp) :
    ∃ G : Frame C (allowed (F \ R.pool)) (Mated π H R (pivots L) μ N D.z),
      G.active = (D.active \ mates T) ∩ eligible H ∧ G.standard ∧ G.aligned ∧
      G.Bound (overhead e k K t) ∧ G.bounded (overhead e k K t) ∧
      G.mass.card + (savings T).card ≤ D.mass.card := by
  obtain ⟨z,hz⟩ := p.values
  let E := D.retire (mates T) z
  let U := E.active ∩ eligible H
  let ψ := Mated π H R (pivots L) μ N D.z
  have hA : mates T ⊆ D.active := mate_sub.trans raw_active
  have hE : mates T ⊆ D.active ∩ eligible H :=
    subset_inter hA (mate_sub.trans (biUnion_subset.mpr he))
  have edit (g) (hg : g ∈ savings T) :
      ∃ (f : Form (Wire (m*m) C.size)) (Q : Finset (Fin (m*m))),
        (Light f ∧ f.deps ⊆ (E.form g).deps) ∧ Disjoint Q U ∧
        Q ⊆ allowed (F \ R.pool) ∧ Q.card ≤ overhead e k K t ∧
        ∀ x, ψ x → Fixed x E.z Q → sig C g x = f.eval (traceAt C x) := by
    obtain ⟨a,h,hg⟩ := mem_biUnion.mp hg
    obtain ⟨f,hf,hg,hv⟩ := a.valid hg
    have h₀ : a.mate ∈ mates T := mem_image_of_mem _ h
    have hd := a.request_clear R H hs
    refine ⟨f,a.request R H ∪ {a.mate},⟨hf,hg⟩,?_,?_,
      (card_union_le _ _).trans (by rw [card_singleton];exact a.request_bound R hb hH),?_⟩
    · refine disjoint_union_left.mpr ⟨hd.mono_right (inter_subset_inter sdiff_subset le_rfl),?_⟩
      exact disjoint_left.mpr fun _ e he => (mem_sdiff.mp (mem_inter.mp he).1).2 ((mem_singleton.mp e).symm ▸ h₀)
    · exact union_subset (a.request_allowed R ha H)
        ((singleton_subset_iff.mpr (a.active a.mate_mem)).trans (D.sub.trans (reserve_expand R)))
    intro x px hx
    have h₁ : Fixed x D.z (a.request R H) := fun j hj =>
      (hx _ (mem_union_left _ hj)).trans (ite_eq_right (fun he =>
        disjoint_left.mp hd hj (hE (mem_inter.mp he).1)))
    apply hv
    exact a.transmit R hc (he _ h) (hn _ h) prep (ht _ h) px h₁
      ((hx _ (mem_union_right _ (mem_singleton_self _))).trans
        ((D.retire_new hA z h₀).trans (hz a h)))
  let _ : Nonempty (Form (Wire (m*m) C.size)) := ⟨.pass (.fixed false)⟩
  choose! f Q h₁ h₂ h₃ h₄ h₅ using edit
  let u : E.Release (allowed (F \ R.pool)) U ψ (savings T) (overhead e k K t) := {
    chosen := biUnion_subset.mpr fun a _ => a.paid
    reserve := reserve_expand R
    keep := inter_subset_left
    smaller := fun _ h => h.1
    port := f
    pins := Q
    operand := h₁
    free := h₂
    aligned := h₃
    bound := h₄
    valid := h₅ }
  have hK : K ≤ overhead e k K t := by unfold overhead;omega
  exact ⟨u.updated,rfl,u.standard ho,u.contexts ha,u.cost (fun g => (hb g).trans hK),
    fun g => (hk g).trans hK,u.gain⟩

end PairedCut

end QGCT.Quantum.Residual.Frame
