module

public import QGCT.Gap.GuardPackShift

/-!
# Program-level inversion of the whole comparison family

The same recovered program realizes all old values.
Consequently the complete gate spectrum shifts by
the advertised amount for nonconstant old outputs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Pack

variable {L : List (Wire r × ℕ)}


theorem forward (L : List (Wire r × ℕ)) {p : Program signature r k}
    (hp : demand L U ⊆ available interpretation p) :
    ∃ q : Program signature (arity L) (k+extra L), outputs L U ⊆ available interpretation q ∧
      q.cost bcost = p.cost bcost + extra L ∧ q.cost notCost = p.cost notCost := by
  induction L generalizing U with
  | nil => exact ⟨p,hp,rfl,rfl⟩
  | cons a L ih =>
    obtain ⟨g,m⟩ := a
    obtain ⟨t,ht,hb,hn⟩ := ih (U:=insert g U) hp
    rw [outputs_insert] at ht
    obtain ⟨q,hq,hb',hn'⟩ := replace_forward m ht
    rw [extra_cons,← add_assoc]
    exact ⟨q,hq,hb'.trans (by rw [hb,add_assoc]),hn'.trans hn⟩

theorem inverse (h : Valid L) {q : Program signature (arity L) k}
    (hq : outputs L U ⊆ available interpretation q) :
    ∃ j, ∃ p : Program signature r j, demand L U ⊆ available interpretation p ∧
      j + extra L ≤ k ∧ p.cost bcost + extra L ≤ q.cost bcost ∧ p.cost notCost ≤ q.cost notCost := by
  induction L generalizing U k with
  | nil => exact ⟨k,q,hq,le_rfl,le_rfl,le_rfl⟩
  | cons a L ih =>
    obtain ⟨g,m⟩ := a
    obtain ⟨l,t,ht,hk,hb,hn⟩ := SortChecks.recover (lifted h.head L)
      (sorts (m:=m) (U:=outputs L U) (q:=q) hq)
    rw [← outputs_insert] at ht
    obtain ⟨j,p,hp,hk',hb',hn'⟩ := ih h.tail ht
    rw [extra_cons]
    exact ⟨j,p,hp,by omega,le_trans (by rw [← add_assoc]; exact Nat.add_le_add_right hb' _) hb,hn'.trans hn⟩

def Raw (U : Pool r) (k b t : ℕ) : Prop :=
  ∃ p : Program signature r k, U ⊆ available interpretation p ∧
    p.cost bcost = b ∧ p.cost notCost = t

theorem pad (o : Op) (m : ℕ) {p : Program signature r k} (hu : U.Nonempty)
    (hp : U ⊆ available interpretation p) :
    ∃ q : Program signature r (k+m), U ⊆ available interpretation q ∧
      ∀ w, q.cost w = p.cost w + m*w o := by
  induction m with
  | zero => exact ⟨p,hp,fun _ => by simp⟩
  | succ m ih =>
    obtain ⟨q,hq,hh⟩ := ih
    obtain ⟨f,hf⟩ := hu
    obtain ⟨t,ht,_,he⟩ := Slices.Full.append q o (fun _ => f) (fun _ => hq hf)
    exact ⟨t,hq.trans ht,fun w => by rw [he,hh,Nat.succ_mul,add_assoc]⟩

theorem Raw.of_budget (hu : U.Nonempty) (hm : Moving U) {b t : ℕ}
    (hp : Resources U k b t) (hk : b+t ≤ k) : Raw U k b t := by
  obtain ⟨u,p,hp,_,hb,ht⟩ := hp
  obtain ⟨v,q,hq,hb',ht',he⟩ := prune p
  have hq' : U ⊆ available interpretation q := fun w hw => hq w (hp hw) (hm w hw)
  obtain ⟨s,hs,hs'⟩ := pad .and (b-q.cost bcost) hu hq'
  obtain ⟨r,hr,hr'⟩ := pad .not (t-q.cost notCost) hu hs
  obtain ⟨z,hz,hz'⟩ := pad (.const false) (k-(b+t)) hu hr
  have hh : k = v + (b-q.cost bcost) + (t-q.cost notCost) + (k-(b+t)) := by omega
  rw [hh]
  refine ⟨z,hz,?_,?_⟩
  · rw [hz',hr',hs']
    change q.cost bcost + (b-q.cost bcost)*1 + (t-q.cost notCost)*0 + (k-(b+t))*0 = b
    omega
  rw [hz',hr',hs']
  change q.cost notCost + (b-q.cost bcost)*0 + (t-q.cost notCost)*1 + (k-(b+t))*0 = t
  omega

theorem demand_moving (h : Valid L) (hu : Moving U) : Moving (demand L U) := by
  rw [demand_eq]
  rintro w (⟨m,hm⟩|hw)
  · exact h _ hm
  exact hu w hw

theorem spectrum (h : Valid L) (hu : Moving U) (k b t : ℕ) :
    Raw (outputs L U) k b t ↔
      ∃ j i, k = j + extra L ∧ b = i + extra L ∧ Raw (demand L U) j i t := by
  constructor
  · rintro ⟨p,hp,rfl,rfl⟩
    by_cases hn : L = []
    · subst L
      exact ⟨_,_,rfl,rfl,p,hp,rfl,rfl⟩
    have hd : (demand L U).Nonempty := by
      obtain ⟨⟨g,m⟩,hm⟩ := List.exists_mem_of_ne_nil _ hn
      rw [demand_eq]
      exact ⟨g,Or.inl ⟨m,hm⟩⟩
    obtain ⟨j,q,hq,hk,hb,ht⟩ := inverse h hp
    have := p.cost_binaryCost_add_notCost.le.trans p.cost_nonconstantCost_le
    refine ⟨k-extra L,p.cost bcost-extra L,by omega,by omega,?_⟩
    exact Raw.of_budget hd (demand_moving h hu) ⟨j,q,hq,by omega,by omega,ht⟩ (by omega)
  rintro ⟨j,i,rfl,rfl,p,hp,rfl,rfl⟩
  exact forward L hp

end Pack

end QGCT.Gap.PairTests.Isolation.Guard
