module

public import QGCT.Quantum.PairedSupply

/-!
# Compiling all graph entries with their prescribed companions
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

lemma complete {A : Device D X p ∅ S read} (h : recorded A key z)
    (Z : Finset (Fin m)) : ∃ B : Device (Z ∪ D) X p ∅ S read, recorded B key z := by
  induction Z using Finset.induction_on with
  | empty => rw [empty_union];exact ⟨A,h⟩
  | @insert i Z _ ih =>
    rw [insert_union]
    by_cases hi : i ∈ Z ∪ D
    · rw [insert_eq_of_mem hi]
      exact ih
    obtain ⟨B,hB⟩ := ih
    refine ⟨B.pad hi,?_⟩
    intro t ht
    obtain ⟨a,ha,b,hb,hn,hp,he,hv⟩ := hB t ht
    refine ⟨a,mem_insert_of_mem ha,b,mem_insert_of_mem hb,hn,hp,he,?_⟩
    intro s x
    simpa only [Device.pad,graft,ite_eq_right hn,
      ite_eq_right (ne_of_mem_of_not_mem ha hi),and_iff_right hb] using hv s x

theorem install (h : recorded A key z) (hl : S ⊆ L) (hs : Supply L key k)
    (hr : ∀ t ∈ R, t.1 ∈ D ∧ t.2 ∈ D ∧ t.1 ≠ p ∧ ¬(t.1 ∈ X ∧ t.2 ∈ X))
    (hm : D.card+5*R.card ≤ k) :
    ∃ T ⊆ L, ∃ B : Device univ X p ∅ T read, recorded B key z := by
  induction R using Finset.induction_on generalizing S D with
  | empty =>
    refine ⟨S,hl,?_⟩
    have H := complete h univ
    rwa [show (univ : Finset (Fin m)) ∪ D = univ from union_eq_left.mpr (subset_univ _)] at H
  | @insert t R ht ih =>
    obtain ⟨a,b⟩ := t
    obtain ⟨ha,hb,hn,hx⟩ := hr (a,b) (mem_insert_self _ _)
    rw [card_insert_of_notMem ht] at hm
    have hc : D.card+5 ≤ k := by omega
    obtain ⟨u,w,r,l,hu,hw,ne,hf,hg,nr,he,eq,nd⟩ := hs.next D (by omega)
    have hp (x y) (hxy : (x,y) ∈ R) : x ∈ D ∧ y ∈ D := by
      obtain ⟨e,f,_⟩ := hr (x,y) (mem_insert_of_mem hxy)
      exact ⟨e,f⟩
    obtain ⟨E,he',hs',B,hB⟩ := extend h ha hb hn hx hp hu hw ne hf hg nr eq nd
      (hc.trans hs.space)
    apply ih hB (insert_subset he hl) _ (by omega)
    intro t ht
    obtain ⟨e,f,u,v⟩ := hr _ (mem_insert_of_mem ht)
    exact ⟨he' e,he' f,u,v⟩

end QGCT.Quantum.Paired
