module

public import QGCT.Quantum.ResidualTwins

/-!
# The two readers have opposite operations and different exits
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

lemma Pair.bit {p' w' : Wire n C.size} (h : D.Pair g b p w) (h' : D.Pair g c p' w') :
    b = c := by
  rcases h with h|h <;> rcases h' with e|e <;>
    have he := h.symm.trans e <;> simpa [merge] using (Form.pair.inj he).1

lemma Pair.both {r s t : Bool} (h : D.Pair g b p w) (a : D.Rules P X Y)
    (hf : D.FixedAt P T r d p s) (hw : D.FixedAt P T r e w t) :
    D.FixedAt P T r (d+e+1) (.gate g) (operation b s t) := by
  apply ((Holds.join hf hw).join (h.value a T r)).map
  intro x hx
  exact hx.2.trans (by rw [hx.1.1,hx.1.2])

lemma Rules.further (a : D.Rules P X Y) (hi : i ∈ D.selected k X Y)
    (ht : D.Twins i g q) (hu : D.Clear Y u) :
    ∃ v ∈ D.exits u, v ≠ g := by
  obtain ⟨v,hv⟩ := a.exit hu
  by_contra! h
  exact a.private_source hi ht (Subset.antisymm
    (fun _ e => mem_singleton.mpr (h _ e))
    (singleton_subset_iff.mpr ((h _ hv) ▸ hv)))

lemma Rules.exclusive {r : Bool} (a : D.Rules P X Y) (hi : i ∈ D.selected k X Y)
    (ht : D.Twins i g q)
    (hf : D.FixedAt P {i} b 1 (.gate g) c)
    (he : D.FixedAt P {i} b 1 (.gate q) r) : False := by
  have hg := safe_reader hi ht.first
  have hq := safe_reader hi ht.second
  obtain ⟨u,hu⟩ := a.exit hg.clear
  obtain ⟨v,hv⟩ := a.exit hq.clear
  have hm := a.receipt hi ht hu hf
  have h' := a.earn (hq.step hv).clear hv he (by decide)
  rw [hm] at h'
  have hvu := ne_of_mem_of_not_mem hv (a.separate hi ht.second ht.first)
  have eq : v = u := mem_singleton.mp
    ((mem_insert.mp ((mem_insert.mp h').resolve_left hvu)).resolve_left (exit_lt hv).ne')
  subst v
  have hs := hg.step hu
  obtain ⟨c',hh⟩ := a.two hs.clear.mass hu hv (fun eq => ht.ne (Wire.gate.inj eq.symm))
  obtain ⟨w,hw⟩ := a.exit hs.clear
  have hp := a.earn (hs.step hw).clear hw (hh.both a hf he) (by decide)
  rw [hm] at hp
  have he' := exit_lt hw
  simp [((exit_lt hu).trans he').ne',((exit_lt hv).trans he').ne',he'.ne'] at hp

lemma Rules.pair (a : D.Rules P X Y) (hi : i ∈ D.selected k X Y)
    (ht : D.Twins i g q) : ∃ b p, D.Pair g b (.input i) p := by
  rcases a.branch (safe_reader hi ht.first).clear.mass ht.first with e|e
  · obtain ⟨b,c,hf⟩ := a.force (safe_reader hi ht.second).clear.mass ht.second
    exact (a.exclusive hi ht (flip a (safe_reader hi ht.first).live e
      (D.raw P b (mem_singleton_self i))) (hf _ (mem_singleton_self i))).elim
  exact e

lemma Rules.other (a : D.Rules P X Y) (hi : i ∈ D.selected k X Y)
    (ht : D.Twins i g q) (hb : D.Pair g b (.input i) p) :
    ∃ w, D.Pair q (!b) (.input i) w := by
  obtain ⟨c,w,hc⟩ := a.pair hi ht.swap
  have hne : c ≠ b := by
    rintro rfl
    have hr := D.raw P c (mem_singleton_self i)
    exact a.exclusive hi ht (hb.force a hr) (hc.force a hr)
  exact ⟨w,by rw [show (!b) = c by cases c <;> cases b <;> simp_all];exact hc⟩

lemma Rules.cannot_force_next (a : D.Rules P X Y) (hi : i ∈ D.selected k X Y)
    (ht : D.Twins i g q) (hu : u ∈ D.exits g)
    (hf : D.FixedAt P {i} b 1 (.gate g) b)
    (he : D.FixedAt P {i} b 2 (.gate u) c) : False := by
  have hs := (safe_reader hi ht.first).step hu
  obtain ⟨v,hv,hn⟩ := a.further hi ht.swap hs.clear
  have hp := a.earn (hs.step hv).clear hv he (by decide)
  rw [a.receipt hi ht hu hf] at hp
  have hl := exit_lt hv
  simp [((exit_lt hu).trans hl).ne',hn,hl.ne'] at hp

lemma Rules.successor (a : D.Rules P X Y) (hi : i ∈ D.selected k X Y)
    (ht : D.Twins i g q) (hb : D.Pair g b (.input i) p) (hu : u ∈ D.exits g) :
    ∃ w, D.Pair u (!b) (.gate g) w := by
  have hf := hb.force a (D.raw P b (mem_singleton_self i))
  rcases a.branch ((safe_reader hi ht.first).step hu).clear.mass hu with h|⟨c,w,hc⟩
  · exact (a.cannot_force_next hi ht hu hf (flip a (live_exit hu) h hf)).elim
  have hne : c ≠ b := by
    rintro rfl
    exact a.cannot_force_next hi ht hu hf (hc.force a hf)
  exact ⟨w,by rw [show (!b) = c by cases c <;> cases b <;> simp_all];exact hc⟩

lemma Rules.different (a : D.Rules P X Y) (hi : i ∈ D.selected k X Y)
    (ht : D.Twins i g q) (hu : u ∈ D.exits g) (hv : v ∈ D.exits q) : u ≠ v := by
  rintro rfl
  obtain ⟨b,p,hg⟩ := a.pair hi ht
  obtain ⟨w,hq⟩ := a.other hi ht hg
  obtain ⟨_,h₁⟩ := a.successor hi ht hg hu
  obtain ⟨_,h₂⟩ := a.successor hi ht.swap hq hv
  have := h₁.bit h₂
  cases b <;> cases this

end Frame

end QGCT.Quantum.Residual
