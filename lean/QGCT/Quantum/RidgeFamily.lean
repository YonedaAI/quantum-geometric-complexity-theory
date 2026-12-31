module

public import QGCT.Quantum.RidgeReveal

/-!
# Packing independent controls for simultaneous transmissions
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x y z : BitString n} {g h q : Fin C.size}
    {S T : Finset (Fin n)} {d : ℕ}

open scoped Classical

variable {μ : Fin n → Fin n} {φ : Fin n → Fin C.size}

/-- Distinct pivots use distinct second labels and distinct charged gates. -/
structure Interlocks (D : Frame C A π) (k d : ℕ) (μ : Fin n → Fin n)
    (φ : Fin n → Fin C.size) (S : Finset (Fin n)) : Prop where
  witness : ∀ i ∈ S, Nonempty (D.Interlock k d i (μ i) (φ i))
  label : Set.InjOn μ S
  gate : Set.InjOn φ S

namespace Interlocks

variable (a : D.Interlocks k d μ φ S)

include a

lemma sub : S ⊆ D.active := fun _ h => (a.witness _ h).some.active (mem_insert_self _ _)

lemma second : S.image μ ⊆ D.active := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact (a.witness _ hi).some.active (by simp)

lemma cheap (hi : i ∈ S) : D.expense (.input i) ≤ k :=
  (a.witness _ hi).some.cheap _ (mem_insert_self _ _)

lemma mono (h : T ⊆ S) : D.Interlocks k d μ φ T :=
  ⟨fun _ ht => a.witness _ (h ht),a.label.mono h,a.gate.mono h⟩

lemma still (px : π x) (py : π y) (hv : Varies x y S)
    (hx : ∀ i ∈ S, Fixed x D.z (D.locks i)) (hg : g ∈ D.live)
    (ht : ∀ i ∈ S, g < φ i) : sig C g x = sig C g y := by
  by_contra hn
  obtain ⟨i,hi,q,hq,h,_⟩ := D.earliestOn px py a.sub hv hx hg hn
  have hu := (a.witness _ hi).some.before _ (mem_insert_self _ _) _ hq
  exact ((ht _ hi).trans hu).not_ge h

end Interlocks

end QGCT.Quantum.Residual.Frame
