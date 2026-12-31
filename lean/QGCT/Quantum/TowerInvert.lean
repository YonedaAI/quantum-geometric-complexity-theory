module

public import QGCT.Quantum.TowerLayer
public import QGCT.Quantum.OutletInner

/-!
# An isolated NOT gate leads to a unique binary gate
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope QGCT.Quantum.Residual.Tower

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i : Fin n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y : Finset (Fin C.size)}

variable {S : Finset (Fin n)} {d e : ℕ}

variable {r t : Fin C.size}
variable {J : Finset (Fin C.size)}

lemma Rules.forced_follow (a : D.Rules P X Y)
    (hg : g ∈ D.mass) (he : g ∈ D.exits q)
    (hh : ∀ c, ∃ b, D.FixedAt P {i} b d (.gate q) c) :
    ∃ b c r, D.FixedAt P {i} b d (.gate q) r ∧
      D.FixedAt P {i} b (d+1) (.gate g) c := by
  rcases a.branch hg he with ht|⟨r,w,ht⟩
  · obtain ⟨b,hb⟩ := hh false
    exact ⟨b,_,_,hb,flip a (D.mass_live hg) ht hb⟩
  obtain ⟨b,hb⟩ := hh r
  exact ⟨b,_,_,hb,ht.force a hb⟩

lemma Rules.invert_forces (a : D.Rules P X Y) (hg : g ∈ D.live)
    (he : D.form g = .pass (.lit (.input i) false)) :
    ∀ c, ∃ b, D.FixedAt P {i} b 1 (.gate g) c := by
  intro c
  refine ⟨!c,?_⟩
  simpa using flip a hg he (D.raw P (!c) (mem_singleton_self i))

/-- Since either value of the inverted signal is available, its
first user can be forced. A second distinct user would then consume
more than three gates on one assignment. -/
lemma Rules.invert_one (a : D.Rules P X Y)
    (hi : i ∈ D.selected k X Y) (hg : g ∈ D.readers (.input i))
    (he : D.form g = .pass (.lit (.input i) false)) (hh : h ∈ D.exits g) :
    D.exits g = {h} := by
  have hs := safe_reader hi hg
  have hu := hs.step hh
  obtain ⟨b,c,r,h₁,h₂⟩ := a.forced_follow hu.clear.mass hh (a.invert_forces hs.live he)
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr hh)
  intro q hq
  by_contra hn
  have hne := notMem_singleton.mp hn
  have hfull := at_three (a.three hi b) (a.direct hs.clear hg (mem_singleton_self i) b)
    (a.earn hu.clear hh h₁ (by decide)) (a.earn (hs.step hq).clear hq h₁ (by decide))
    (exit_lt hh).ne (exit_lt hq).ne hne.symm
  obtain ⟨v,hv⟩ := a.exit hu.clear
  have hv' := a.earn (hu.step hv).clear hv h₂ (by decide)
  rw [hfull] at hv'
  have hvq : v = q := by
    simpa [((exit_lt hh).trans (exit_lt hv)).ne',(exit_lt hv).ne'] using hv'
  subst v
  obtain ⟨t,h₃⟩ := a.two (hs.step hq).clear.mass hq hv (fun e => (exit_lt hh).ne
    (Wire.gate.inj e.symm))
  obtain ⟨u,hu'⟩ := a.exit (hs.step hq).clear
  have h₄ := a.earn ((hs.step hq).step hu').clear hu' (h₃.both a h₁ h₂) (by decide)
  rw [hfull] at h₄
  simp [((exit_lt hq).trans (exit_lt hu')).ne',((exit_lt hv).trans (exit_lt hu')).ne',
    (exit_lt hu').ne'] at h₄

lemma Rules.invert_next (a : D.Rules P X Y)
    (hi : i ∈ D.selected k X Y) (hg : g ∈ D.readers (.input i))
    (he : D.form g = .pass (.lit (.input i) false)) (hh : h ∈ D.exits g) :
    ∃ b w, D.Pair h b (.gate g) w := by
  have hs := safe_reader hi hg
  have hu := hs.step hh
  rcases a.branch hu.clear.mass hh with h'|e
  swap
  · exact e
  have hf (c : Bool) : ∃ b, D.FixedAt P {i} b 2 (.gate h) c := by
    obtain ⟨b,hb⟩ := a.invert_forces hs.live he (!c)
    exact ⟨b,by simpa using flip a hu.live h' hb⟩
  obtain ⟨q,hq⟩ := a.exit hu.clear
  have hv := hu.step hq
  obtain ⟨b,c,r,h₁,h₂⟩ := a.forced_follow hv.clear.mass hq hf
  have hfull := at_three (a.three hi b) (a.direct hs.clear hg (mem_singleton_self i) b)
    ((Saved.fixed h₁ (by decide)).mem hu.clear) ((Saved.fixed h₂ (by decide)).mem hv.clear)
    (exit_lt hh).ne ((exit_lt hh).trans (exit_lt hq)).ne (exit_lt hq).ne
  obtain ⟨u,ht⟩ := a.exit hv.clear
  have h₃ := a.earn (hv.step ht).clear ht h₂ (by decide)
  rw [hfull] at h₃
  simp [((exit_lt hh).trans ((exit_lt hq).trans (exit_lt ht))).ne',
    ((exit_lt hq).trans (exit_lt ht)).ne',(exit_lt ht).ne'] at h₃

end QGCT.Quantum.Residual.Frame
