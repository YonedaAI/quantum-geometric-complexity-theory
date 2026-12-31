module

public import QGCT.Quantum.PairedRoute

/-!
# One programmable link and any distinct off-diagonal companion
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

lemma spare (h : D.card < m) : ∃ v, v ∉ D := by
  obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card
    (show D.card < (univ : Finset (Fin m)).card by simpa)
  exact ⟨v,hv⟩

lemma fresh (h : D.card+5 ≤ m) (q : Fin m) :
    ∃ v, v ∉ insert q (insert w (insert u D)) := by
  apply spare
  have := card_insert_le u D
  have := card_insert_le w (insert u D)
  have := card_insert_le q (insert w (insert u D))
  omega

lemma extend {B : Device D X p (insert (a,b) R) S read} {r l : Fin m}
    (h : recorded B key z) (ha : a ∈ D) (hb : b ∈ D) (hn : a ≠ p)
    (hx : ¬ (a ∈ X ∧ b ∈ X))
    (hr : ∀ x y, (x,y) ∈ R → x ∈ D ∧ y ∈ D)
    (hu : u ∉ D) (hw : w ∉ D) (ne : u ≠ w)
    (hf : r ∉ D) (hg : l ∉ D) (nr : r ≠ l)
    (he : key (edge u w) = edge r l) (hi : (r,l) ≠ (u,w))
    (hm : D.card+5 ≤ m) :
    ∃ E : Finset (Fin m), D ⊆ E ∧ E.card ≤ D.card+5 ∧
      ∃ C : Device E X p R (insert (edge u w) S) read, recorded C key z := by
  have route (v : Fin m) (hv : v ∉ insert w (insert u D)) : Route B u w v key z :=
    ⟨⟨⟨hu,hw,by simp only [mem_insert,not_or] at hv;exact hv.2.2,ne,by
      simp only [mem_insert,not_or] at hv;grind,by simp only [mem_insert,not_or] at hv;grind⟩,
      B.backup,ha,hb,hn⟩,hx,hr,h⟩
  by_cases e : (r,l) = (w,u)
  · obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    rw [h₁,h₂] at he
    obtain ⟨v,hv⟩ := fresh (u:=u) (w:=w) hm u
    obtain ⟨q,hq⟩ := spare (D:=zone D u w v) ((Route.zone_size).trans_lt (by omega))
    exact (route v (fun h => hv (mem_insert_of_mem h))).returned hq he
  have hside : ∃ s q, s ∉ D ∧ q ∉ insert w (insert u D) ∧ q ≠ s ∧
      (key (edge u w) = edge s q ∨ key (edge u w) = edge q s) := by
    by_cases hq : l ∈ insert w (insert u D)
    · refine ⟨l,r,hg,?_,nr,Or.inr he⟩
      simp only [mem_insert] at hq ⊢
      grind
    exact ⟨r,l,hf,hq,nr.symm,Or.inl he⟩
  obtain ⟨s,q,hs,hq,nq,eq⟩ := hside
  obtain ⟨v,hv,hvs⟩ : ∃ v, v ∉ insert q (insert w (insert u D)) ∧ s ∈ zone D u w v := by
    by_cases h' : s ∈ insert w (insert u D)
    · obtain ⟨v,hv⟩ := fresh (u:=u) (w:=w) hm q
      exact ⟨v,hv,mem_insert_of_mem h'⟩
    exact ⟨s,by simp [h',nq.symm],mem_insert_self _ _⟩
  have hq' : q ∉ zone D u w v := by
    have : v ≠ q := (not_or.mp (mt mem_insert.mpr hv)).1
    simp [zone,hq,this.symm]
  obtain ⟨d,hd⟩ := spare (D:=insert q (zone D u w v)) ((card_insert_le _ _).trans_lt (by
    have := Route.zone_size (u:=u) (w:=w) (v:=v) (D:=D)
    omega))
  exact (route v (not_or.mp (mt mem_insert.mpr hv)).2).adjoining hvs hs hq' hd eq

end QGCT.Quantum.Paired
