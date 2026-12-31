module

public import QGCT.Quantum.PairedProgram

/-!
# An address mode with prescribed partners of every changed bit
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

theorem address (hi : i ∈ arcInputs m) (hj : j ∈ arcInputs m) (hl : l ∈ arcInputs m)
    (hne : i ≠ j) (ho : Apart i j l)
    (hxi : i ∈ internal X) (hxj : j ∈ internal X) (hxl : l ∈ internal X)
    (hX : X.card ≤ k) (hc : Supply L key (budget k)) (z : BitString (m*m)) :
    ∃ g : BitString (m*m) → BitString (m*m),
      (∀ x, directedHamiltonian m (g x) = ((x i && x l) || x j)) ∧
      (∀ x r, r ∈ internal X → g x r = x r) ∧
      (∀ x y r, x r = y r → g x r = g y r) ∧
      ∃ T ⊆ L, (∀ x r, r ∈ T → g x (key r) = z (key r)) ∧
        (∀ x r, r ∈ arcInputs m → r ∈ internal X → Pivotal T (g x) r) := by
  obtain ⟨p,T,ht,A,hA⟩ := program (read:=query (X:=X) i j l) hX hc z
    (fun _ => initial hi hj hl hne ho hxi hxj hxl)
  refine ⟨A.word none,A.word_read none,A.word_data none,A.word_input none,T,ht,?_,?_⟩
  · intro x r hr
    obtain ⟨a,_,b,_,_,_,e,h⟩ := hA r hr
    rw [e]
    exact Bool.eq_iff_iff.mpr ((A.word_edge _ _ _ _).trans (h _ _))
  intro x r hr hx
  exact A.pivotal none (some ⟨r,mem_inter.mpr ⟨hr,hx⟩⟩) x (fun _ => rfl)

end QGCT.Quantum.Paired
