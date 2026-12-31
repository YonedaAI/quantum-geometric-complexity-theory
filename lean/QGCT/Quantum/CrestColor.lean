module

public import QGCT.Quantum.CrestForcing

/-!
# Color constraints on the users of a first merge
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x y : BitString n} {g h q u v : Fin C.size}
    {p w : Wire n C.size} {b c : Bool} {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ}
    {U : Finset (Fin C.size)} {r s t : Fin C.size} {α : Fin n}

open scoped Classical

private lemma absorption (b x y : Bool) : operation (!b) (operation b x y) x = x := by
  cases b <;> cases x <;> cases y <;> rfl

lemma Rules.no_feedthrough (a : D.Rules P X Y) (hc : D.Clear Y u)
    (hg : D.Pair g b p w) (hu : D.Pair u (!b) (.gate g) p) : False := by
  apply a.no_alias (b:=false) hc
  refine Saved.copy hu.right (((hg.value a ∅ false).join (hu.value a ∅ false)).map ?_)
    (by decide)
  intro x hx
  exact hx.2.trans (by rw [show traceAt C x (.gate g) = _ from hx.1,absorption])

lemma Root.no_direct (a : D.Root k P X Y U q b) (hr : D.Regular k P X Y)
    (hu : u ∈ D.frontline k X Y) (he : u ∈ D.exits q)
    (hp : D.Pair u b (.input i) p) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,J⟩ := a
  obtain ⟨j,hj,r,h⟩ := front hu
  obtain ⟨c,hc⟩ := hr.two (safe_front hu).clear.mass h.first he (by simp)
  rw [hc.bit hp] at hc
  obtain ⟨v,hv,ht⟩ := hr.merged J.remaining J.begins J.swap.begins J.gj
    (feeds J.site.left) (feeds J.site.right)
  have hq : v ∈ D.exits q := mem_filter.mpr ⟨(mem_sdiff.mp hv).1,ht⟩
  obtain ⟨t,ht⟩ := hr.exit (safe_front hu).clear
  by_cases hn : t ∈ D.exits q
  · obtain ⟨_,hs⟩ := hr.successor hj h hc ht
    obtain ⟨_,ht'⟩ := hr.two ((safe_front hu).step ht).clear.mass ht hn
      (fun e => (exit_lt he).ne (Wire.gate.inj e))
    rw [ht'.bit hs] at ht'
    exact hr.no_feedthrough ((safe_front hu).step ht).clear hc.swap ht'
  rw [J.forced_only hc.swap ht hn] at hq
  exact (mem_sdiff.mp hv).2 (mem_singleton.mp hq ▸ hu)

lemma Root.terminal (a : D.Root k P X Y U q b) (hr : D.Regular k P X Y)
    (hp : D.Pair u c (.gate q) p) (he : D.exits u ⊆ D.frontline k X Y) :
    c = !b := by
  apply Bool.eq_not_of_ne
  rintro rfl
  have hc := (a.safe.step hp.left).clear
  obtain ⟨v,hv⟩ := hr.exit hc
  have ht := hr.terminal_size hc he
  obtain ⟨_,_,_,_,_,_,_,_,J⟩ := a
  rw [J.forced_private hp hv,card_singleton] at ht
  omega

lemma Join.no_two_forced (J : D.Join k P X Y i j g r h s q b)
    (ha : D.Pair u b (.gate q) p) (hb : D.Pair v b (.gate u) w)
    (hR : D.Regular k P X Y) : False := by
  have ht := (J.safe.step ha.left).step hb.left
  have hf := hb.force J.toRules (ha.force J.toRules J.fixed)
  let T := ({i,j} : Finset _)
  have hd : T ⊆ D.doubles k X Y := insert_subset (double_of_twins J.left J.first)
    (singleton_subset_iff.mpr (double_of_twins J.right J.second))
  obtain ⟨t,he⟩ := J.exit ht.clear
  have hnext : ∃ r ∈ D.paid P Y T b, v < r ∧ r ∉ D.marks T := by
    by_cases hn : t ∈ D.marks T
    · obtain ⟨α,hα,h⟩ := mem_biUnion.mp hn
      obtain ⟨_,hp⟩ := J.toRules.two (ht.step he).clear.mass he h (by simp)
      have hh := hp.constant J.toRules hf (D.raw _ _ hα)
      obtain ⟨w,hw⟩ := J.exit (ht.step he).clear
      exact ⟨w,J.earn ((ht.step he).step hw).clear hw hh (by decide),
        (exit_lt he).trans (exit_lt hw),fun e =>
          (mem_sdiff.mp (hR.external (marked_front hd hn) hw)).2 (marked_front hd e)⟩
    exact ⟨t,J.earn (ht.step he).clear he hf (by decide),exit_lt he,hn⟩
  obtain ⟨t,ht,hlt,hn⟩ := hnext
  have hh : D.marks T = ({g,r} : Finset _) ∪ {h,s} := by
    rw [marks,show T = {i,j} from rfl,biUnion_insert,singleton_biUnion,
      J.toRules.twins J.left J.first,J.toRules.twins J.right J.second]
  rw [hh] at hn
  rw [show T = {i,j} from rfl,J.forced_receipt ha hb.left] at ht
  have h₁ := (exit_lt hb.left).trans hlt
  have h₂ := (exit_lt ha.left).trans h₁
  simp only [mem_insert,mem_singleton,mem_union,hlt.ne',h₁.ne',h₂.ne'] at hn ht
  tauto

end QGCT.Quantum.Residual.Frame
