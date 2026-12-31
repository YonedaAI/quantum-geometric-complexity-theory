module

public import QGCT.Quantum.ContourPins

/-!
# Counterfactual tests before spending an active assignment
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
    {a b : D.Trial k K e} {L M T : Finset (D.Trial k K e)}

open scoped Classical

namespace Trial

lemma transmit (a : D.Trial k K e) (R : Marks F l)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (he : a.labels ⊆ eligible H) (hs : Disjoint a.labels (keys L))
    (ht : ∀ b ∈ L, a.stamp < b.stamp)
    (hx : Projected π H R (keys L) D.locks D.z x)
    (hy : Fixed x D.z (a.request R H)) :
    D.TestsAt a.labels (D.marker a.pivot) x ∧ Fixed x D.z a.old := by
  obtain ⟨U,hu,hz,hm⟩ := hx.2 (fun _ h => hy _ (mem_union_right _ h))
  have h₁ : Fixed x D.z a.old := fun _ h =>
    hy _ (mem_union_left _ (mem_union_left _ h))
  have h₂ (j) (hj : j ∈ a.labels) : Fixed x D.z (R.flags j) := fun _ h =>
    hy _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,h⟩)))
  have hU := hu.trans (keys_sub L)
  refine ⟨⟨hx.1,?_⟩,h₁⟩
  intro i hi
  obtain ⟨y,py,hxy,hh⟩ := hm _ (he hi) (h₂ i hi)
  refine ⟨y,py,fun _ h => (hxy _ (fun e => disjoint_left.mp hs h (hu e))).symm,
    fun _ h => hxy _ (fun e => h (hU e)),?_,?_⟩
  · intro v hv hl
    by_contra hn
    obtain ⟨j,hj,q,hq,hv',_⟩ := D.earliestOn hx.1 py hU hxy hz hv hn
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (hu hj)
    have h' : q.val ≤ v.val := hv'
    exact ((show v.val < a.stamp from hl).trans (ht _ hb)).not_ge
      ((b.marker_lt hq).trans h')
  intro u hv
  obtain ⟨pu,eq⟩ := hh a.labels he h₂ _ hv
  have h : traceAt C u (C.outputs 0) = directedHamiltonian m u := congrFun (hc u) 0
  rw [D.output] at h
  exact ⟨pu,h.trans eq⟩

lemma Packed.values (p : Packed T) :
    ∃ z : BitString (m*m), ∀ a ∈ T, Fixed z a.value a.retire := by
  rcases eq_empty_or_nonempty T with he|⟨c,_⟩
  · exact ⟨D.z,by simp [he]⟩
  let _ : Nonempty (D.Trial k K e) := ⟨c⟩
  have hw (i) (hi : i ∈ assigned T) : ∃ a ∈ T, i ∈ a.retire := mem_biUnion.mp hi
  choose! f hf hv using hw
  refine ⟨fun i => (f i).value i,?_⟩
  intro a ha i hi
  have h : i ∈ assigned T := mem_biUnion.mpr ⟨a,ha,hi⟩
  have eq : f i = a := by
    by_contra ne
    exact disjoint_left.mp (p (hf i h) ha ne).1 ((f i).chosen (hv i h)) (a.chosen hi)
  exact congrArg (fun b : D.Trial k K e => b.value i) eq

end Trial

end QGCT.Quantum.Residual.Frame
