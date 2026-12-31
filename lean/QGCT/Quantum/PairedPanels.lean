module

public import QGCT.Quantum.PairedAddress

/-!
# Keeping the activation promise while setting each partner
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Paired

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Scope
open QGCT.Quantum.Bridge Equiv.Perm

variable {m k : ℕ} {J : Type} {D X : Finset (Fin m)} {p a b u w v q d : Fin m}
    {R : Finset (Arc m)} {L S : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool}
    {key : Fin (m*m) → Fin (m*m)} {z : BitString (m*m)}
    {A : Device D X p R S read}

open scoped Classical

open QGCT.Quantum.Shield Equiv

variable {i j l : Fin (m*m)}

open QGCT.Quantum.Beacon

def Enabled (L : Finset (Fin (m*m))) (key : Fin (m*m) → Fin (m*m))
    (z x : BitString (m*m)) :=
  ∃ T ⊆ L, (∀ i ∈ T, x (key i) = z (key i)) ∧
    ∀ i ∈ arcInputs m, Fixed x z (flags i) → Pivotal T x i

private lemma commute {g : BitString (m*m) → BitString (m*m)}
    (own : ∀ x, Fixed (g x) x (internal X))
    (stable : ∀ x y r, x r = y r → g x r = g y r)
    (hi : i ∈ internal X) (hj : j ∈ internal X) (hl : l ∈ internal X)
    (x : BitString (m*m)) (a b t : Bool) :
    table i j l (g x) a b t = g (table i j l x a b t) := by
  funext r
  by_cases hr : r ∈ internal X
  · rw [own _ _ hr]
    simp only [table,own _ _ hr]
  have he : table i j l x a b t r = x r := by
    simp [table,(ne_of_mem_of_not_mem hi hr).symm,(ne_of_mem_of_not_mem hj hr).symm,
      (ne_of_mem_of_not_mem hl hr).symm]
  rw [stable _ _ _ he]
  simp [table,(ne_of_mem_of_not_mem hi hr).symm,(ne_of_mem_of_not_mem hj hr).symm,
    (ne_of_mem_of_not_mem hl hr).symm]

theorem rich (z : BitString (m*m)) (hm : 2 ≤ m)
    (hk : ∀ i ∈ L, key i ∈ arcInputs m) (hc : Supply L key (budget (6*k+6))) :
    Promised.Rich (Enabled L key z) k := by
  intro f hf
  refine ⟨Subset.refl _,?_⟩
  intro i hi j hj l hl hij ho R _ _ _ hR y
  let U := insert i (insert j (insert l R))
  let X := vertices U
  have hU : U ⊆ internal X := vertices_internal _
  have hX : X.card ≤ 6*k+6 := by
    have := card_insert_le l R
    have := card_insert_le j (insert l R)
    have := card_insert_le i (insert j (insert l R))
    exact (vertices_card _).trans (by unfold U;omega)
  have hxi := hU (show i ∈ U by simp [U])
  have hxj := hU (show j ∈ U by simp [U])
  have hxl := hU (show l ∈ U by simp [U])
  obtain ⟨g,read,own,stable,T,ht,hc',piv⟩ := Paired.address hi hj hl hij ho hxi hxj hxl hX hc z
  let F := fun x => mark z X (g x)
  have ho' (x) : Fixed (F x) x (internal X) :=
    fun r hr => (mark_internal z X (g x) r hr).trans (own _ _ hr)
  have hs (x y r) (h : x r = y r) : F x r = F y r := by
    simp [F,mark,mix,stable _ _ _ h]
  have he (x) : Enabled L key z (F x) := by
    refine ⟨T,ht,fun i hi => (mark_arc _ _ _ _ (hk i (ht hi))).trans (hc' _ i hi),?_⟩
    intro r hr hf
    exact mark_pivotal _ _ hm (piv _ _ hr (mark_active hf))
  refine ⟨F y,fun _ hr => ho' _ _ (hU (by simp [U,hr])),?_⟩
  intro a b t
  obtain ⟨h₁,h₂⟩ := distinct hl ho
  rw [commute ho' hs hxi hxj hxl,hf _ (he _)]
  unfold F
  rw [same hm (mark_arc _ _ _),read]
  simp [table,hij.symm,h₁,h₂]


end QGCT.Quantum.Paired
