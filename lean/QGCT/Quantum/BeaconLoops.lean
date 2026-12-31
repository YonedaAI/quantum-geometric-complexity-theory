module

public import QGCT.Quantum.PromisedTransmit

/-!
# Two local flags for each candidate transmission

The diagonal input bits do not affect Hamiltonicity. They can therefore
indicate the vertices needed on one addressable panel, without assuming
that a promise applies uniformly to a large data square.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Beacon

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Scope
open QGCT.Quantum.Shield

variable {m k : ℕ} {X : Finset (Fin m)} {i j l : Fin (m*m)}
    {W T L : Finset (Fin (m*m))} {z x y : BitString (m*m)}

/-- A vertex is selected when its own loop matches a prescribed bit. -/
def flags (i : Fin (m*m)) := (vertices {i}).image (fun v : Fin m => edge v v)

lemma flags_size (i : Fin (m*m)) : (flags i).card ≤ 2 := by
  exact card_image_le.trans ((vertices_card _).trans (by simp))

lemma loop_not_arc (v : Fin m) : edge v v ∉ arcInputs m := by
  simp [arcInputs,edge]

lemma flags_sub (i : Fin (m*m)) : flags i ⊆ (arcInputs m)ᶜ := by
  intro r hr
  obtain ⟨v,_,rfl⟩ := mem_image.mp hr
  exact mem_compl.mpr (loop_not_arc _)

lemma same (hm : 2 ≤ m) (hx : Fixed x y (arcInputs m)) :
    directedHamiltonian m x = directedHamiltonian m y := by
  have hn : (Set.univ : Set (Fin m)).Nontrivial :=
    ⟨⟨0,by omega⟩,Set.mem_univ _,⟨1,by omega⟩,Set.mem_univ _,
      fun he => Nat.zero_ne_one (congrArg Fin.val he)⟩
  apply Bool.eq_iff_iff.mpr
  simp only [directedHamiltonian_iff]
  apply exists_congr
  intro ρ
  apply and_congr_right
  intro hρ
  apply forall_congr'
  intro v
  have he : edge v (ρ v) ∈ arcInputs m := by
    simp [arcInputs,edge,(hρ.apply_ne hn (Set.mem_univ v)).symm]
  exact iff_of_eq (congrArg (· = true) (hx _ he))

def mark (z : BitString (m*m)) (X : Finset (Fin m)) (x : BitString (m*m)) :=
  mix (arcInputs m ∪ internal X) x (fun r => !(z r))

lemma mark_arc (z : BitString (m*m)) (X : Finset (Fin m)) (x : BitString (m*m)) :
    Fixed (mark z X x) x (arcInputs m) := by
  intro r hr
  simp [mark,mix,hr]

lemma mark_internal (z : BitString (m*m)) (X : Finset (Fin m)) (x : BitString (m*m)) :
    Fixed (mark z X x) x (internal X) := by
  intro r hr
  simp [mark,mix,hr]

lemma mark_active (h : Fixed (mark z X x) z (flags i)) : i ∈ internal X := by
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  have hs : a ∈ vertices {edge a b} ∧ b ∈ vertices {edge a b} :=
    incident (mem_singleton_self _)
  have hh (v) (hv : v ∈ vertices {edge a b}) : v ∈ X := by
    by_contra hn
    have hl : edge v v ∈ flags (edge a b) := mem_image_of_mem _ hv
    have he := h _ hl
    simp [mark,mix,loop_not_arc,internal_iff,hn] at he
  exact internal_iff.mpr ⟨hh _ hs.1,hh _ hs.2⟩

lemma mark_varies (z : BitString (m*m)) (X : Finset (Fin m)) (h : Varies x y L) :
    Varies (mark z X x) (mark z X y) L := by
  intro r hr
  simp [mark,mix,h _ hr]

lemma mark_pivotal (z : BitString (m*m)) (X : Finset (Fin m))
    (hm : 2 ≤ m) (h : Bridge.Pivotal L x i) : Bridge.Pivotal L (mark z X x) i := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  refine ⟨_,_,mark_varies z X hu,mark_varies z X hv,?_⟩
  rwa [same hm (mark_arc _ _ _),same hm (mark_arc _ _ v)]

end QGCT.Quantum.Beacon
