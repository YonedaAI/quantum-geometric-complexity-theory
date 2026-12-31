module

public import QGCT.Quantum.ResidualCascade

/-!
# A residual reader cannot serve two double labels
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}

variable {r s t l : Fin C.size}

namespace Joint

variable (J : D.Joint k P X Y i j g r s h u u b)

include J

lemma common : D.Pair u b (.gate r) (.gate s) := by
  obtain ⟨_,h⟩ := J.ushape
  obtain ⟨_,hh⟩ := J.toRules.two J.usafe.clear.mass J.two J.three
    (fun e => J.distinct (Wire.gate.inj e.symm))
  rw [hh.bit h] at hh
  exact hh

lemma hu_no : u ∉ D.exits h := by
  intro e
  have he := feeds e
  rw [J.common.deps] at he
  simp [J.hr,J.swap.hr] at he

omit J in
private lemma absorb (b i j x y : Bool) :
    operation (!b) (operation b i j)
      (operation b (operation (!b) i x) (operation (!b) j y)) =
    operation b (operation (!b) i x) (operation (!b) j y) := by
  cases b <;> cases i <;> cases j <;> simp [operation]

lemma uh_no : h ∉ D.exits u := by
  intro e
  obtain ⟨_,ht⟩ := J.hshape
  obtain ⟨_,hh⟩ := J.toRules.two J.hsafe.clear.mass J.one e (fun h => J.ug (Wire.gate.inj h))
  rw [hh.bit ht] at hh
  obtain ⟨p,hr⟩ := J.rshape
  obtain ⟨w,hs⟩ := J.swap.rshape
  apply J.toRules.no_alias (b:=false) J.hsafe.clear
  have hall := ((((J.middle.value J.toRules ∅ false).join (hr.value J.toRules ∅ false)).join
    (hs.value J.toRules ∅ false)).join (J.common.value J.toRules ∅ false)).join
      (hh.value J.toRules ∅ false)
  refine Saved.copy e (hall.map ?_) (by decide)
  intro x hx
  obtain ⟨⟨⟨⟨eg,er⟩,es⟩,eu⟩,eh⟩ := hx
  change sig C h x = sig C u x
  change sig C h x = operation (!b) (sig C g x) (sig C u x) at eh
  change sig C u x = operation b (sig C r x) (sig C s x) at eu
  rw [eh,eu,er,es,eg,absorb]

lemma impossible : False := by
  obtain ⟨t,ht,hn,hm⟩ := J.leaves
  have he := J.toRules.earn (J.hsafe.step ht).clear ht J.hfixed (by decide)
  have hl := exit_lt ht
  have nt := ne_of_mem_of_not_mem ht J.hu_no
  have eq := J.covers he (by simp [hn,hm,hl.ne',((exit_lt J.one).trans hl).ne',nt])
  obtain ⟨l,hu⟩ := J.toRules.exit J.usafe.clear
  have hf := J.common.constant J.toRules J.rfixed J.sfixed
  have ht' := J.toRules.earn (J.usafe.step hu).clear hu hf (by decide)
  rw [eq] at ht'
  have lng : l ≠ g := by
    intro e
    subst l
    have h := feeds hu
    rw [J.middle.deps] at h
    simp at h
  have hd := exit_lt hu
  have h₁ := (exit_lt J.two).trans hd
  have h₂ := (exit_lt J.three).trans hd
  have hn' := ne_of_mem_of_not_mem hu J.uh_no
  have hlt : l = t := by simpa [lng,hd.ne',h₁.ne',h₂.ne',hn'] using ht'
  subst l
  obtain ⟨_,hp⟩ := J.toRules.two (J.hsafe.step ht).clear.mass ht hu
    (fun e => J.hu (Wire.gate.inj e.symm))
  have hv := hp.constant J.toRules J.hfixed hf
  obtain ⟨q,hq⟩ := J.toRules.exit (J.hsafe.step ht).clear
  have hq' := J.toRules.earn ((J.hsafe.step ht).step hq).clear hq hv (by decide)
  rw [eq] at hq'
  have h₃ := exit_lt hq
  simp [h₃.ne',(hl.trans h₃).ne',(hd.trans h₃).ne',(h₁.trans h₃).ne',
    (h₂.trans h₃).ne',((exit_lt J.one).trans (hl.trans h₃)).ne'] at hq'

end Joint

theorem Rules.unique_of_sealed (a : D.Rules P X Y) (h₀ : D.sealed P X Y) (ht : D.SwapTest k)
    (hi : i ∈ D.selected k X Y) (hj : j ∈ D.selected k X Y)
    (hr : D.Twins i g r) (hs : D.Twins j g s) : i = j := by
  by_contra hn
  have he := a.not_parallel ht hi hj hn hr hs
  obtain ⟨b,hg⟩ := a.two (safe_reader hi hr.first).clear.mass hr.first hs.first
    (fun e => hn (Wire.input.inj e.symm))
  obtain ⟨h,hh⟩ := a.exit (safe_reader hi hr.first).clear
  obtain ⟨u,hu⟩ := a.exit (safe_reader hi hr.second).clear
  obtain ⟨v,hv⟩ := a.exit (safe_reader hj hs.second).clear
  have H : D.Joint k P X Y i j g r s h u v b :=
    ⟨a,h₀,hi,hj,hn,hr,hs,he,hg,hh,hu,hv⟩
  obtain rfl := H.same
  exact H.impossible

end Frame

end QGCT.Quantum.Residual
