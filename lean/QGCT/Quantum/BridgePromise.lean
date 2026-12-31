module

public import QGCT.Quantum.BridgeAddress
public import QGCT.Quantum.ShieldRate

/-!
# The three-charge bound with a semantic promise

For each designated coordinate either its value is a specified
default or it can be made pivotal just by varying a fixed set of
addresses. Even an implementation required to be correct only in
that case must pass all the three-row tests. A separate set of
coordinates may be permanently fixed.
-/

@[expose] public section

noncomputable section

open Finset Cslib QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Shield
open QGCT.Quantum.Scope

namespace QGCT.Quantum.Bridge

variable {m k : ℕ} {X B : Finset (Fin m)} {i j l : Fin (m*m)}
    {W T L : Finset (Fin (m*m))} {z c : BitString (m*m)} {f : BooleanFunction (m*m)}

def Enabled (W L : Finset (Fin (m*m))) (c x : BitString (m*m)) :=
  ∀ i ∈ W, x i = c i ∨ Pivotal L x i

def Faithful (f : BooleanFunction (m*m)) (T : Finset (Fin (m*m))) (z : BitString (m*m))
    (W L : Finset (Fin (m*m))) (c : BitString (m*m)) :=
  ∀ x, Enabled W L c (mix T z x) → f x = problem T z x

def capacity (k : ℕ) := reserve (6*k+6)

private lemma commutes {g : BitString (m*m) → BitString (m*m)}
    (own : ∀ x r, r ∈ internal B → g x r = x r)
    (stable : ∀ x y r, x r = y r → g x r = g y r) (hT : T ⊆ internal B)
    (x z : BitString (m*m)) :
    mix T z (g x) = g (mix T z x) := by
  funext r
  by_cases hr : r ∈ T
  · rw [own _ _ (hT hr)]
    simp [mix,hr]
  simpa [mix,hr] using stable x (mix T z x) r (by simp [mix,hr])

private lemma table_commutes {g : BitString (m*m) → BitString (m*m)}
    (own : ∀ x r, r ∈ internal B → g x r = x r)
    (stable : ∀ x y r, x r = y r → g x r = g y r)
    (hi : i ∈ internal B) (hj : j ∈ internal B) (hl : l ∈ internal B)
    (x : BitString (m*m)) (a b t : Bool) :
    table i j l (g x) a b t = g (table i j l x a b t) := by
  funext r
  by_cases hr : r ∈ internal B
  · rw [own _ _ hr]
    simp only [table,own _ _ hr]
  have he : table i j l x a b t r = x r := by
    simp [table,(ne_of_mem_of_not_mem hi hr).symm,(ne_of_mem_of_not_mem hj hr).symm,
      (ne_of_mem_of_not_mem hl hr).symm]
  rw [stable _ _ _ he]
  simp [table,(ne_of_mem_of_not_mem hi hr).symm,(ne_of_mem_of_not_mem hj hr).symm,
    (ne_of_mem_of_not_mem hl hr).symm]

theorem Faithful.panels_in (hf : Faithful f T z W L c)
    (hW : W ⊆ free T) (hw : W ⊆ internal B) (ht : T ⊆ internal B)
    (hc : Room B L (capacity k)) :
    Panels f (free T) k := by
  refine ⟨sdiff_subset,?_⟩
  intro i hi j hj l hl hij ho R hir hjr hlr hR y
  obtain ⟨hi,hit⟩ := mem_sdiff.mp hi
  obtain ⟨hj,hjt⟩ := mem_sdiff.mp hj
  obtain ⟨hl,hlt⟩ := mem_sdiff.mp hl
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
  obtain ⟨g,read,own,stable,piv⟩ := address_in hi hj hl hij ho hxi hxj hxl hX hc
  have hx : internal X ⊆ internal (B ∪ X) := internal_mono subset_union_right
  have hb : internal B ⊆ internal (B ∪ X) := internal_mono subset_union_left
  let d := mix R y c
  refine ⟨g d,?_,?_⟩
  · intro r hr
    rw [own _ _ (hx (hU (by simp [U,hr])))]
    simp [d,mix,hr]
  intro a b t
  let x := table i j l d a b t
  rw [table_commutes own stable (hx hxi) (hx hxj) (hx hxl)]
  have hmix : mix T z (g x) = g (mix T z x) := commutes own stable (ht.trans hb) _ _
  have he : Enabled W L c (mix T z (g x)) := by
    rw [hmix]
    intro r hr
    obtain ⟨hr',hrt⟩ := mem_sdiff.mp (hW hr)
    by_cases h : r ∈ internal X
    · exact Or.inr (piv _ _ hr' h)
    have hn : r ∉ U := fun h' => h (hU h')
    simp only [U,mem_insert,not_or] at hn
    left
    rw [own _ _ (hb (hw hr))]
    simp [x,d,table,mix,hrt,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2]
  obtain ⟨h₁,h₂⟩ := distinct hl ho
  change f (g x) = _
  rw [hf _ he,problem,hmix,read]
  simp [mix,hit,hjt,hlt,x,table,hij.symm,h₁,h₂]

theorem Faithful.panels (hf : Faithful f T z W L c)
    (hW : W ⊆ free T) (hw : W ⊆ internal B) (ht : T ⊆ internal B)
    (hL : L ⊆ arcInputs m) (hc : 2*(B.card+capacity k)*m < L.card) :
    Panels f (free T) k :=
  hf.panels_in hW hw ht (Room.of_count hL hc)

end QGCT.Quantum.Bridge
