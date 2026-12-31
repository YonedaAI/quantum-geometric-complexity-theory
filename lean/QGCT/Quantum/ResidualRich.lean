module

public import QGCT.Quantum.ResidualEnabled

/-!
# Arbitrary bounded guards leave the promised tables available
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open Equiv.Perm

variable {m k t : ℕ} {J : Type} {D X W B : Finset (Fin m)} {p a b u w v q d : Fin m}
    {R : Finset (Arc m)} {L S : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool}
    {U : Fin (m*m) → Finset (Fin m)} {z : BitString (m*m)}
    {A : Device D X p R S read}

open scoped Classical

open QGCT.Quantum.Shield QGCT.Quantum.Beacon Equiv

variable {i j l : Fin (m*m)} {M : Fin (m*m) → Finset (Fin (m*m))} {x y : BitString (m*m)}

private lemma initial (hi : i ∈ arcInputs m) (hj : j ∈ arcInputs m) (hl : l ∈ arcInputs m)
    (hne : i ≠ j) (ho : Apart i j l)
    (hxi : i ∈ internal X) (hxj : j ∈ internal X) (hxl : l ∈ internal X)
    (hs : X ⊆ D) (hm : 2*(X.card+12) ≤ D.card) (s : modes X) :
    Menu D X (query i j l s) := by
  cases s with
  | some r =>
    obtain ⟨t,ht⟩ := r
    obtain ⟨ha,hx⟩ := mem_inter.mp ht
    obtain ⟨⟨a,v⟩,hav,rfl⟩ := mem_image.mp ha
    exact Menu.single hs (internal_iff.mp hx).1 (internal_iff.mp hx).2 (mem_activeArcs.mp hav).1 hm
  | none =>
    obtain ⟨⟨a,v⟩,hav,rfl⟩ := mem_image.mp hi
    obtain ⟨⟨g,d⟩,hgd,rfl⟩ := mem_image.mp hj
    obtain ⟨⟨b,e⟩,hbe,rfl⟩ := mem_image.mp hl
    obtain ⟨ha,hv⟩ := internal_iff.mp hxi
    obtain ⟨hg,hd⟩ := internal_iff.mp hxj
    obtain ⟨hb,he⟩ := internal_iff.mp hxl
    let T : Finset (Fin (m*m)) := {edge a v,edge g d}
    have hh : a ∈ vertices T ∧ v ∈ vertices T := incident (mem_insert_self _ _)
    have hh' : g ∈ vertices T ∧ d ∈ vertices T := incident (mem_insert_of_mem (mem_singleton_self _))
    have hh'' : b ∉ vertices T ∧ e ∉ vertices T := misses ho
    have hf : Fresh a v g d b e := by
      have := (mem_activeArcs.mp hbe).1
      constructor <;> grind
    exact Menu.triple hs ha hv hg hd hb he (mem_activeArcs.mp hav).1 (mem_activeArcs.mp hgd).1
      (fun h => hne (congrArg finProdFinEquiv h)) hf (by omega)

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

theorem rich (z : BitString (m*m)) (hm : 2 ≤ m) (hB : B.card ≤ t)
    (ho : Offers L (fun i => vertices (M i)) B (size (6*k+6) t))
    (hsup : ∀ i ∈ L, (vertices (M i)).card ≤ t) (hspace : size (6*k+6) t ≤ m)
    (hM : ∀ i ∈ L, M i ⊆ arcInputs m) (hn : ∀ i ∈ L, i ∉ M i) :
    Panel (Enabled B L M z) (directedHamiltonian m) (eligible B) k := by
  refine ⟨eligible_sub _,?_⟩
  intro i hi j hj l hl hij hop R _ _ _ hR y
  let V := insert i (insert j (insert l R))
  let X := vertices V \ B
  have hV : V ⊆ internal (X ∪ B) :=
    (vertices_internal V).trans (internal_mono (fun a ha => by
      by_cases ht : a ∈ B
      · exact mem_union_right _ ht
      exact mem_union_left _ (mem_sdiff.mpr ⟨ha,ht⟩)))
  have hX : X.card ≤ 6*k+6 := by
    have := card_insert_le l R
    have := card_insert_le j (insert l R)
    have := card_insert_le i (insert j (insert l R))
    exact ((card_le_card sdiff_subset).trans (vertices_card V)).trans (by unfold V;omega)
  have hxi := inside hi (hV (show i ∈ V by simp [V]))
  have hxj := inside hj (hV (show j ∈ V by simp [V]))
  have hxl := inside hl (hV (show l ∈ V by simp [V]))
  have ha := eligible_sub _ hi
  have hb := eligible_sub _ hj
  have hc := eligible_sub _ hl
  obtain ⟨p,T,ht,A,hA⟩ := program (read:=query (X:=X) i j l) hX sdiff_disjoint hB ho hsup
    hspace (plan X B y z) (fun _ => initial ha hb hc hij hop hxi hxj hxl)
  let F := fun x => mark z (X ∪ B) (A.word none x)
  have own (x) : Fixed (F x) x (internal X) :=
    fun r hr => (mark_internal z _ _ r (internal_mono subset_union_left hr)).trans
      (A.word_data _ _ _ hr)
  have stable (x y r) (h : x r = y r) : F x r = F y r := by
    unfold F mark mix
    exact if_congr Iff.rfl (A.word_input none x y r h) rfl
  have he (x) : Enabled B L M z (F x) := by
    intro hz
    have he' : Fixed (A.word none x) z (internal B) :=
      fun _ h => (mark_internal _ _ _ _ (internal_mono subset_union_right h)).symm.trans (hz _ h)
    refine ⟨T,ht,?_,?_⟩
    · intro r hr a h
      exact (mark_arc _ _ _ _ (hM _ (ht hr) h)).trans
        (hA.controlled _ _ he' hr (hM _ (ht hr)) (hn _ (ht hr)) _ h)
    intro r hr hf
    have hX' := inside hr (mark_active hf)
    exact mark_pivotal _ _ hm (A.pivotal none (some ⟨r,
      mem_inter.mpr ⟨eligible_sub _ hr,hX'⟩⟩) x (fun _ => rfl))
  refine ⟨F y,?_,?_,?_⟩
  · intro r hr
    have hrv := hV (show r ∈ V by simp [V,hr])
    exact (mark_internal _ _ _ _ hrv).trans (hA.internal_value _ _ _ hrv (fun _ => rfl))
  · intro a b t
    rw [commute own stable hxi hxj hxl]
    exact he _
  intro a b t
  obtain ⟨h₁,h₂⟩ := distinct hc hop
  rw [commute own stable hxi hxj hxl]
  unfold F
  rw [same hm (mark_arc _ _ _)]
  exact (A.word_read none (table i j l y a b t)).trans (by simp [query,table,hij.symm,h₁,h₂])

end QGCT.Quantum.Residual
