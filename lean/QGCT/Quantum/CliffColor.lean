module

public import QGCT.Quantum.CliffFan
public import QGCT.Quantum.RidgeTint

/-!
# Propagating the two polarities through the chamber
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {x z : BitString n} {g h q u v : Fin C.size}
    {p : Wire n C.size} {b c : Bool} {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {d e : ℕ}
    {U V : Finset (Fin C.size)} {r : Fin C.size} {W : Finset (Fin C.size)}

open scoped Classical

variable {F : Finset (Fin C.size)}

open Fringe (tint)

namespace Six

variable (a : D.Six k P X Y T U V F)

include a

omit a in
def signal (D : Frame C A π) (U : Finset (Fin C.size)) (T : Finset (Fin n))
    (g : Fin C.size) (b : Bool) :=
  g ∈ U ∧ ∃ i ∈ T, ∃ p, D.Pair g b (.input i) p

omit a in
def hue (D : Frame C A π) (U V : Finset (Fin C.size)) (T : Finset (Fin n))
    (g : Fin C.size) (b : Bool) :=
  (g ∈ U → signal D U T g b) ∧
    (∃ r, signal D U T r b ∧ r ≤ g) ∧
    ∀ x, π x → (∀ r ∈ U ∪ V, Fixed x D.z (D.context r)) →
      (∀ q, signal D U T q b → q ≤ g → sig C q x = b) → sig C g x = b

lemma leaf_hue (hg : g ∈ U) : ∃ b, hue D U V T g b := by
  obtain ⟨i,hi,r,hr⟩ := front (a.direct hg)
  obtain ⟨c,p,hp⟩ := a.pair hi hr
  have ht : i ∈ T := a.labels.symm ▸ origin (double_of_twins hi hr) hg hr.first
  have hc : signal D U T g c := ⟨hg,i,ht,_,hp⟩
  exact ⟨c,fun _ => hc,⟨_,hc,le_rfl⟩,fun _ _ _ h => h _ hc le_rfl⟩

/-- Only the leaves of one polarity need to be set to fix a given site.
The polarity may depend on the site. -/
lemma internal_hue (hg : g ∈ U ∪ V) : ∃ b, hue D U V T g b := by
  by_contra h
  let W := (U ∪ V).filter fun r => ¬ ∃ b, hue D U V T r b
  obtain ⟨v,hv,hm⟩ := exists_min_image W id ⟨_,mem_filter.mpr ⟨hg,h⟩⟩
  obtain ⟨hv,hn⟩ := mem_filter.mp hv
  have hv' : v ∈ V := (mem_union.mp hv).resolve_left fun e => hn (a.leaf_hue e)
  have h₀ : v ∉ U := disjoint_right.mp a.disjoint hv'
  have earlier (q) (hq : q ∈ U ∪ V) (he : v ∈ D.exits q) :
      ∃ b, hue D U V T q b := by
    by_contra h
    exact (exit_lt he).not_ge (hm _ (mem_filter.mpr ⟨hq,h⟩))
  obtain ⟨q,hq,u,hu,_,c,hp⟩ := a.pair_at hv'
  obtain ⟨b,_,⟨t,ht,ht'⟩,hf⟩ := earlier _ hq hp.left
  obtain ⟨d,_,⟨s,hs,hs'⟩,he⟩ := earlier _ hu hp.right
  apply hn
  by_cases e : c = b
  · subst c
    refine ⟨b,fun h => (h₀ h).elim,⟨_,ht,ht'.trans (exit_lt hp.left).le⟩,?_⟩
    intro x px hx ht
    have hfx : traceAt C x (.gate q) = b := hf _ px hx (fun _ h e => ht _ h (e.trans (exit_lt hp.left).le))
    rw [hp.equation px (hx _ hv),hfx,merge_forces]
  by_cases e' : c = d
  · subst c
    refine ⟨d,fun h => (h₀ h).elim,⟨_,hs,hs'.trans (exit_lt hp.right).le⟩,?_⟩
    intro x px hx ht
    have hfx : traceAt C x (.gate u) = d := he _ px hx (fun _ h e => ht _ h (e.trans (exit_lt hp.right).le))
    rw [hp.swap.equation px (hx _ hv),hfx,merge_forces]
  have eq : b = d := (Bool.eq_not_of_ne (Ne.symm e)).trans
    (Bool.eq_not_of_ne (Ne.symm e')).symm
  subst d
  refine ⟨b,fun h => (h₀ h).elim,⟨_,ht,ht'.trans (exit_lt hp.left).le⟩,?_⟩
  intro x px hx ht
  have h₁ : traceAt C x (.gate q) = b := hf _ px hx (fun _ h e => ht _ h (e.trans (exit_lt hp.left).le))
  have h₂ : traceAt C x (.gate u) = b := he _ px hx (fun _ h e => ht _ h (e.trans (exit_lt hp.right).le))
  rw [hp.equation px (hx _ hv),h₁,h₂,merge_both]

lemma pinned {S : Finset (Fin n)}
    (h : ∀ x, π x → (∀ r ∈ U ∪ V, Fixed x D.z (D.context r)) →
      Fixed x (fun _ => b) S → sig C g x = b) : D.FixedAt (8*P) S b 2 (.gate g) b := by
  refine ⟨(U ∪ V).biUnion D.context,?_,?_,?_⟩
  · intro i hi
    obtain ⟨g,_,hg⟩ := mem_biUnion.mp hi
    exact mem_sdiff.mpr ⟨a.aligned g hg,disjoint_left.mp (D.free _) hg⟩
  · exact (Scope.Masking.Anchors.union_cost fun _ _ => a.bound _).trans
      (by rw [a.gates];omega)
  exact fun _ px hx ht => h _ px
    (fun g hg _ h => hx _ (mem_biUnion.mpr ⟨_,hg,h⟩)) ht

end Six

end QGCT.Quantum.Residual.Frame
