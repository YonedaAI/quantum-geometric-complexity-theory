module

public import QGCT.Quantum.TowerSide

/-!
# Embedding a finite switch device in a promised circuit
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Tower

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon Equiv Equiv.Perm

variable {m k t : ℕ} {J : Type} {D E X W B F : Finset (Fin m)}
    {p a b : Fin m} {S : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool} {i j : Fin (m*m)}
    {z x y : BitString (m*m)}
    {π : BitString (m*m) → Prop}

open scoped Classical

variable {A : Device D X p ∅ S read}

def encode (A : Device D X p ∅ S read) (s : J) (x : BitString (m*m)) :=
  fun i => decide (A.graph s x (pair i).1 (pair i).2)

def packet (A : Device D X p ∅ S read) (W F : Finset (Fin m))
    (z : BitString (m*m)) (s : J) (x : BitString (m*m)) :=
  mix (internal D ∩ arcInputs m) (encode A s x) (mix (flexibleSet D W F) x z)

lemma edge_packet (s : J) (ha : a ∈ D) (hb : b ∈ D) (hn : a ≠ b) :
    packet A W F z s x (edge a b) = true ↔ A.graph s x a b := by
  have ht : edge a b ∈ arcInputs m := by simp [arcInputs,edge,hn]
  simp [packet,mix,internal_iff,ha,hb,ht,encode]

lemma pass_packet (s : J) (h : i ∈ flexibleSet D W F) (hn : i ∉ internal D ∩ arcInputs m) :
    packet A W F z s x i = x i := by
  unfold packet mix
  rw [ite_eq_right hn,ite_eq_left h]

lemma vary_packet (s : J) :
    Varies (packet A W F z s x) z (flexibleSet D W F) := by
  intro i hi
  have hn : i ∉ internal D ∩ arcInputs m := fun h =>
    hi (mem_union_left _ (internal_mono subset_union_left (mem_inter.mp h).1))
  unfold packet mix
  rw [ite_eq_right hn,ite_eq_right hi]

lemma own_packet (s : J) (h : i ∈ internal X) :
    packet A W F z s x i = x i := by
  have hd := internal_mono A.sub h
  by_cases ht : i ∈ arcInputs m
  · obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨ha,hb⟩ := internal_iff.mp h
    have hn : a ≠ b := fun e => by subst b;exact loop_not_arc a ht
    exact Bool.eq_iff_iff.mpr ((edge_packet s (A.sub ha) (A.sub hb) hn).trans
      (A.data _ _ _ _ ha hb))
  exact pass_packet s (mem_union_left _ (internal_mono subset_union_left hd))
    (fun e => ht (mem_inter.mp e).2)

lemma input_packet (s : J) (h : x i = y i) :
    packet A W F z s x i = packet A W F z s y i := by
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  by_cases ht : edge a b ∈ internal D ∩ arcInputs m
  · obtain ⟨ha,hb⟩ := internal_iff.mp (mem_inter.mp ht).1
    unfold packet mix
    rw [ite_eq_left ht,ite_eq_left ht]
    simp [encode,A.input s x y a b ha hb (fun _ _ => h)]
  unfold packet mix
  rw [ite_eq_right ht,ite_eq_right ht,h]

lemma switch_packet (s t : J) :
    Varies (packet A W F z s x) (packet A W F z t x) S := by
  intro i hi
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  by_cases ht : edge a b ∈ internal D ∩ arcInputs m
  · obtain ⟨ha,hb⟩ := internal_iff.mp (mem_inter.mp ht).1
    unfold packet mix
    rw [ite_eq_left ht,ite_eq_left ht]
    simp [encode,A.program s t x a b ha hb (notMem_empty _) hi]
  unfold packet mix
  rw [ite_eq_right ht,ite_eq_right ht]

def carries (A : Device D X p ∅ S read) (π : BitString (m*m) → Prop)
    (W F : Finset (Fin m)) (z : BitString (m*m)) :=
  ∀ s x, π (packet A W F z s x) ∧ directedHamiltonian m (packet A W F z s x) = read s x

theorem Lift.carrier (h : Lift π B F k) (hs : B ⊆ W) (hd : Disjoint D W)
    (hk : D.card + 2*W.card ≤ k) (hm : k+W.card ≤ m)
    (ha : 1 < D.card) (A : Device D X p ∅ S read) (s : J) :
    ∃ z, carries A π W F z := by
  obtain ⟨z,hz⟩ := h.enlarge hs hk hm D le_rfl hd p A.backup (A.graph s (fun _ => false) p)
  refine ⟨z,fun j x => ?_⟩
  obtain ⟨px,he⟩ := hz _ (vary_packet (A:=A) (x:=x) j)
  refine ⟨px,he.trans ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [result,decide_eq_true_eq,← A.spans]
  apply spans_off ha
  intro a ha b hb hn
  by_cases e : a = p
  · subst a
    rw [restore,ite_eq_left rfl]
    exact A.constant _ _ _ _ _ hb
  rw [restore,ite_eq_right e]
  exact edge_packet _ ha hb hn

end QGCT.Quantum.Residual.Tower
