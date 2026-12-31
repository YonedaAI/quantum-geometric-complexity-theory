module

public import QGCT.Quantum.CrestTriple

/-!
# Excluding all saturated three-site components
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {d e : ℕ} {U V : Finset (Fin C.size)}
    {r t : Fin C.size} {τ : ℕ}

open scoped Classical

namespace Small

variable (a : D.Small k P X Y U {q,u,v})

include a

lemma last_change (hr : D.Regular k (8*P) X Y) (hqu : q < u) (huv : u < v)
    (hq : D.Root k P X Y U q b) (hu : D.Arm k X Y U q u b)
    (hv : D.Arm k X Y U u v (!b)) : False := by
  obtain ⟨T,ht,hc,he,h₁,g,hg,hp⟩ := hq.triple a.toBasin hu hqu.ne
  have h₂ := hp.constant a.toRules hg h₁
  obtain ⟨_,_,hv'⟩ := hv.pair
  rw [Bool.not_not] at hv'
  have h₃ := hv'.force a.toRules h₂
  refine a.mixed hr hqu huv hq hu hv ht hc ?_ h₁ h₂ (Holds.weaken h₃ (by decide)) ?_
  · intro i hi
    obtain ⟨t,ht',w,hw,_⟩ := he _ hi
    exact ⟨t,ht',w,hw⟩
  intro r hr' _ h
  obtain ⟨i,hi,hr''⟩ := mem_biUnion.mp h
  obtain ⟨t,_,_,ht',ha⟩ := he _ hi
  have hn : t ≠ r := by
    have hl := exit_lt hr'
    rcases ha with h|h
    · exact (((exit_lt h).trans hqu).trans hl).ne
    exact ((exit_lt h).trans hl).ne
  exact hq.prevent a.toBasin hp.swap (.inl (by simp)) (ht hi)
    ⟨ht'.left,hr'',hn⟩ ha hr'

lemma middle_change (hr : D.Regular k (8*P) X Y) (hqu : q < u) (huv : u < v)
    (hq : D.Root k P X Y U q b) (hu : D.Arm k X Y U q u (!b))
    (hv : D.Arm k X Y U u v b) : False := by
  obtain ⟨T,ht,hc,he,h₁,g,hg,hp⟩ := hq.triple a.toBasin hv (hqu.trans huv).ne
  obtain ⟨_,_,hu'⟩ := hu.pair
  rw [Bool.not_not] at hu'
  have h₂ := hu'.force a.toRules h₁
  have h₃ := hp.constant a.toRules hg h₂
  refine a.mixed hr hqu huv hq hu hv ht hc ?_ h₁ (Holds.weaken h₂ (by decide))
    (Holds.weaken h₃ (by decide)) ?_
  · intro i hi
    obtain ⟨t,ht',w,hw,_⟩ := he _ hi
    exact ⟨t,ht',w,hw⟩
  intro r hr' hn
  obtain ⟨_,_,_,_,_,_,_,_,J⟩ := hq
  rw [J.forced_private hu' hv.after] at hr'
  exact (hn (mem_singleton.mp hr')).elim

lemma both_change (hq : D.Root k P X Y U q b) (hu : D.Arm k X Y U q u (!b))
    (hv : D.Arm k X Y U u v (!b)) : False := by
  obtain ⟨_,_,hu'⟩ := hu.pair
  obtain ⟨_,_,hv'⟩ := hv.pair
  rw [Bool.not_not] at hu' hv'
  obtain ⟨_,_,_,_,_,_,_,_,J⟩ := hq
  exact J.no_two_forced hu' hv' a.toRegular

end Small

theorem Small.impossible (a : D.Small k P X Y U V) (hr : D.Regular k (8*P) X Y) :
    False := by
  obtain ⟨q,u,v,b,rfl,hqu,huv,hq,he⟩ := a.geometry
  rcases he with ⟨_,_,hu,hv⟩|⟨c,d,hu,hv⟩
  · exact a.balanced hqu huv hq hu hv
  by_cases hc : c = b
  · subst c
    by_cases hd : d = b
    · exact a.chain hqu huv hq hu (hd ▸ hv)
    exact a.last_change hr hqu huv hq hu (Bool.eq_not_of_ne hd ▸ hv)
  rw [Bool.eq_not_of_ne hc] at hu
  by_cases hd : d = b
  · exact a.middle_change hr hqu huv hq hu (hd ▸ hv)
  exact a.both_change hq hu (Bool.eq_not_of_ne hd ▸ hv)

theorem Escapes.crest_chamber (a : D.Escapes k P X Y τ) (h : D.ClearQuads k P X Y)
    (hr : D.Regular k (8*P) X Y) :
    4*(D.trapped k X Y τ).card ≤ 5*(D.chamber k X Y τ).card :=
  (a.basin h).ratio (fun e => e.impossible hr)

end QGCT.Quantum.Residual.Frame
