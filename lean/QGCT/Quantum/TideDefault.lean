module

public import QGCT.Quantum.TideMate

/-!
# An initial setting on which each companion opposes its pivot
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
def prime (S : Finset (Fin (m*m))) (μ : Fin (m*m) → Fin (m*m))
    (x : BitString (m*m)) (j : Fin (m*m)) :=
  if h : ∃ i ∈ S, μ i = j then !(x h.choose) else x j

lemma primary (hi : i ∈ S) : prime S μ x i = x i := by
  refine dite_eq_right ?_
  rintro ⟨j,hj,he⟩
  exact disjoint_left.mp a.apart (a.sub hi) (mem_image.mpr ⟨_,a.sub hj,he⟩)

lemma companion (hi : i ∈ S) : prime S μ x (μ i) = !x i := by
  have h : ∃ j ∈ S, μ j = μ i := ⟨i,hi,rfl⟩
  have eq := a.distinct (a.sub h.choose_spec.1) (a.sub hi) h.choose_spec.2
  rw [prime,dite_eq_left h,eq]

lemma preset (R : Marks F l) (s : J) (hE : E ⊆ X)
    (hv : Varies x (prime S μ (packet A W F y s (R.neutral z))) (flexibleSet E H (F \ R.pool))) :
    ∀ i ∈ S, x (μ i) = !x i := by
  intro i hi
  have h : i ∉ flexibleSet E H (F \ R.pool) := by
    intro h
    have hb : back i ∈ alternatives μ M i := mem_insert_of_mem (mem_insert_self _ _)
    obtain ⟨u,hu,w,hw,_,_,hr,_⟩ := a.pending.reverse _ hi
    change back i = edge u w at hr
    obtain ⟨⟨d,e⟩,rfl⟩ := (finProdFinEquiv : Arc m ≃ _).surjective i
    change edge d e ∈ flexibleSet E H (F \ R.pool) at h
    change back (edge d e) = edge u w at hr
    have he := congrArg pair hr
    simp only [back_edge,pair_edge,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    change back (edge d e) ∈ alternatives μ M (edge d e) at hb
    rw [back_edge] at hb
    have hs := (a.pending.safe _ hi _ (incident hb).1).2.1
    rcases mem_union.mp h with h|h
    · obtain ⟨h₁,h₂⟩ := internal_iff.mp h
      have hx (j) (hj : j ∈ E ∪ H) (he : j ∈ D) : j ∈ X :=
        hE ((mem_union.mp hj).resolve_right fun h =>
          disjoint_left.mp a.pending.apart he (a.pending.common h))
      exact hs (hx _ h₂ hu)
    exact disjoint_left.mp loop_free h (a.arcs_pivot (a.sub hi))
  rw [hv _ (a.off hE hi),hv _ h,a.primary hi,a.companion hi]

end PairedDevice

end QGCT.Quantum.Residual.Tower
