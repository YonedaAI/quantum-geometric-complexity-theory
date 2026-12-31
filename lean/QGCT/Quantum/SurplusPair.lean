module

public import QGCT.Quantum.SurplusTied

/-!
# Two readers of opposite operations

Away from the reserved neighborhood, two readers already pay for
three gates by forcing one of them. Any additional reader or second
successor would exceed the local budget. Readers of equal operation
would have to share a successor which would itself be forced.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

variable {n : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {i j : Fin n} {g h k p q r s t : Fin C.size} {b c : Bool}

structure Frame (A : Finset (Gain C E)) : Prop extends MaxTied A where
  normal : Normal C

abbrev Reads (C : Circuit signature n 1) (i : Fin n) (g : Fin C.size) :=
  Wire.input i ∈ args C g

abbrev Feeds (C : Circuit signature n 1) (g h : Fin C.size) :=
  Wire.gate g ∈ args C h

lemma Stem.other (a : Stem A i) (g : Fin C.size) :
    ∃ r, g ≠ r ∧ Reads C i r := by
  obtain ⟨r,s,hrs,hr,hs⟩ := a.pair
  by_cases e : g = r
  · exact ⟨s,e ▸ hrs,hs⟩
  exact ⟨r,e,hr⟩

lemma Stem.open1 (a : Stem A i) (eg : Reads C i g) : OpenGate A g :=
  a.safe.gate eg

lemma Stem.open2 (a : Stem A i) (eg : Reads C i g) (e : Feeds C g h) : OpenGate A h :=
  (a.safe.tail eg).gate e

lemma Frame.seed_no_direct (f : Frame A) (a : Stem A i) (eg : Reads C i g)
    (e : Feeds C g h) : ¬ Reads C i h :=
  fun eh => fork f.normal (a.open1 eg).binary (a.open1 eh).binary eg eh e

lemma Frame.seed_triple (f : Frame A) (a : Stem A i) (eg : Reads C i g)
    (er : Reads C i r) (ne : g ≠ r) (e : Feeds C g h)
    (ht : t ∈ ready A i i (bit C g)) : t = g ∨ t = r ∨ t = h := by
  have hx := Fixed.first C i i (bit C g)
  have hg := a.open1 eg
  exact f.tight_at a.mem a.free (hx.ready hg eg) (hx.ready (a.open1 er) er)
    ((hx.force hg.binary eg rfl).ready (a.open2 eg e) e)
    ne (before e).ne (fun h => f.seed_no_direct a eg e (h ▸ er)) ht

lemma Frame.seed_double (f : Frame A) (a : Stem A i) (eg : Reads C i g)
    (er : Reads C i r) (ne : g ≠ r) (et : Reads C i t) : t = g ∨ t = r := by
  obtain ⟨h,e⟩ := (a.open1 eg).next f.normal
  rcases f.seed_triple a eg er ne e ((Fixed.first _ _ _ _).ready (a.open1 et) et) with
    h | h | h
  · exact Or.inl h
  · exact Or.inr h
  exact (f.seed_no_direct a eg e (h ▸ et)).elim

lemma Frame.seed_sole (f : Frame A) (a : Stem A i) (eg : Reads C i g)
    (e : Feeds C g h) : Sole C g h := by
  obtain ⟨r,ne,er⟩ := a.other g
  intro t et
  have hx := Fixed.first C i i (bit C g)
  rcases f.seed_triple a eg er ne e
      ((hx.force (a.open1 eg).binary eg rfl).ready (a.open2 eg et) et) with
    h | h | h
  · exact ((before et).ne h.symm).elim
  · exact (f.seed_no_direct a eg et (h.symm ▸ er)).elim
  exact h

lemma Frame.seed_different (f : Frame A) (a : Stem A i) (eg : Reads C i g)
    (er : Reads C i r) (ne : g ≠ r) (e : Feeds C g h) (hc : Safe A 1 (.gate h)) :
    bit C g ≠ bit C r := by
  intro eq
  obtain ⟨k,e'⟩ := (a.open1 er).next f.normal
  have hx := Fixed.first C i i (bit C g)
  have hr := hx.force (a.open1 er).binary er eq
  have hkh : k = h := by
    rcases f.seed_triple a eg er ne e (hr.ready (a.open2 er e') e') with h | h | h
    · exact (f.seed_no_direct a er e' (h.symm ▸ eg)).elim
    · exact ((before e').ne h.symm).elim
    exact h
  subst k
  have oh := a.open2 eg e
  have hh := (hx.force (a.open1 eg).binary eg rfl).both hr
    (oh.binary.both e e' (fun eq => ne (Wire.gate.inj eq)))
  obtain ⟨t,et⟩ := oh.next f.normal
  rcases f.seed_triple a eg er ne e (hh.ready (hc.gate et) et) with h | h | h
  · exact (((before e).trans (before et)).ne h.symm).elim
  · exact (((before e').trans (before et)).ne h.symm).elim
  exact (before et).ne h.symm

lemma Label.other (a : Label A i) (g : Fin C.size) :
    ∃ r, g ≠ r ∧ Reads C i r :=
  a.stem.other g

lemma Label.open1 (a : Label A i) (eg : Reads C i g) : OpenGate A g :=
  a.stem.open1 eg

lemma Label.open2 (a : Label A i) (eg : Reads C i g) (e : Feeds C g h) : OpenGate A h :=
  a.stem.open2 eg e

lemma Label.open3 (a : Label A i) (eg : Reads C i g) (e : Feeds C g h)
    (e' : Feeds C h k) : OpenGate A k := ((a.safe.tail eg).tail e).gate e'

lemma Label.open4 (a : Label A i) (hf : Brief.Fused C E 3 i)
    (eg : Reads C i g) (e : Feeds C g h)
    (e' : Feeds C h k) (e'' : Feeds C k t) : OpenGate A t :=
  ((((a.guard.resolve_right (not_not.mpr hf)).tail eg).tail e).tail e').gate e''

lemma Frame.no_direct (f : Frame A) (a : Label A i) (eg : Reads C i g)
    (e : Feeds C g h) : ¬ Reads C i h :=
  f.seed_no_direct a.stem eg e

lemma Frame.triple (f : Frame A) (a : Label A i) (eg : Reads C i g)
    (er : Reads C i r) (ne : g ≠ r) (e : Feeds C g h)
    (ht : t ∈ ready A i i (bit C g)) : t = g ∨ t = r ∨ t = h :=
  f.seed_triple a.stem eg er ne e ht

lemma Frame.double (f : Frame A) (a : Label A i) (eg : Reads C i g)
    (er : Reads C i r) (ne : g ≠ r) (et : Reads C i t) : t = g ∨ t = r :=
  f.seed_double a.stem eg er ne et

lemma Frame.sole (f : Frame A) (a : Label A i) (eg : Reads C i g)
    (e : Feeds C g h) : Sole C g h :=
  f.seed_sole a.stem eg e

lemma Frame.different (f : Frame A) (a : Label A i) (eg : Reads C i g)
    (er : Reads C i r) (ne : g ≠ r) : bit C g ≠ bit C r := by
  obtain ⟨h,e⟩ := (a.open1 eg).next f.normal
  exact f.seed_different a.stem eg er ne e ((a.safe.tail eg).tail e)

end QGCT.Quantum.Surplus
