module

public import QGCT.Quantum.SurplusBinary

/-!
# Absorption precludes short paths back to a repeated variable
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

variable {n : ℕ} {C : Circuit signature n 1}
  {g r h t : Fin C.size} {w : Wire n C.size}

lemma fork (hn : Normal C) (bg : Binary C g) (br : Binary C r)
    (eg : w ∈ args C g) (er : w ∈ args C r) : Wire.gate g ∉ args C r := by
  intro e
  obtain ⟨u,hu⟩ := bg.pair eg
  have hg : w.rank < (Wire.gate g : Wire n C.size).rank := Nat.lt_succ_of_le (earlier eg)
  have hr := br.both er e (ne_of_apply_ne Wire.rank hg.ne)
  by_cases he : bit C r = bit C g
  · apply hr.no_shorter hn (z:=u) (Nat.lt_succ_of_le (earlier hu.right))
    intro x
    rw [hr.eval,hu.eval,he]
    exact (show ∀ b x y, logic b x (logic b x y) = logic b x y by decide) _ _ _
  apply hr.no_shorter hn hg
  intro x
  rw [hr.eval,hu.eval]
  exact (show ∀ a b x y, a ≠ b → logic a x (logic b x y) = logic a x x by decide)
    _ _ _ _ he

lemma blocked (hn : Normal C) (bg : Binary C g) (br : Binary C r) (bh : Binary C h)
    (eg : w ∈ args C g) (er : w ∈ args C r) (opp : bit C g ≠ bit C r)
    (e : Wire.gate g ∈ args C h) : Wire.gate h ∉ args C r := by
  intro e'
  obtain ⟨u,hu⟩ := bg.pair eg
  obtain ⟨v,hv⟩ := bh.pair e
  have hw : w.rank < (Wire.gate h : Wire n C.size).rank :=
    Nat.lt_succ_of_le ((earlier eg).trans (before e).le)
  have hr := br.both er e' (ne_of_apply_ne Wire.rank hw.ne)
  by_cases he : bit C h = bit C r
  · apply hr.no_shorter hn (z:=v) (Nat.lt_succ_of_le (earlier hv.right))
    intro x
    rw [hr.eval,hv.eval,hu.eval,he]
    exact (show ∀ a b x y z, a ≠ b →
      logic b x (logic b (logic a x y) z) = logic b x z by decide) _ _ _ _ _ opp
  apply hr.no_shorter hn hw
  intro x
  rw [hr.eval,hv.eval,hu.eval]
  exact (show ∀ a b c x y z, a ≠ b → c ≠ b →
    logic b x (logic c (logic a x y) z) = logic b x x by decide) _ _ _ _ _ _ opp he

lemma opposite_exits (hn : Normal C) (bg : Binary C g) (br : Binary C r) (bh : Binary C h)
    (eg : w ∈ args C g) (er : w ∈ args C r) (opp : bit C g ≠ bit C r)
    (e : Wire.gate g ∈ args C h) : Wire.gate r ∉ args C h := by
  intro e'
  obtain ⟨u,hu⟩ := bg.pair eg
  obtain ⟨v,hv⟩ := br.pair er
  have hne : (Wire.gate g : Wire n C.size) ≠ .gate r := by
    rintro ⟨⟩;exact opp rfl
  by_cases he : bit C h = bit C g
  · have hh := bh.both e e' hne
    apply hh.no_shorter hn (z:=w) (Nat.lt_succ_of_le (earlier er))
    intro x
    rw [hh.eval,hu.eval,hv.eval,he]
    exact (show ∀ a b x y z, a ≠ b →
      logic a (logic a x y) (logic b x z) = logic a (logic a x y) x by decide)
      _ _ _ _ _ opp
  have hh := bh.both e' e hne.symm
  apply hh.no_shorter hn (z:=w) (Nat.lt_succ_of_le (earlier eg))
  intro x
  rw [hh.eval,hu.eval,hv.eval]
  exact (show ∀ a b c x y z, a ≠ b → c ≠ a →
    logic c (logic b x z) (logic a x y) = logic c (logic b x z) x by decide)
    _ _ _ _ _ _ opp he

lemma no_alias (hn : Normal C) (bh : Binary C h) (e : Wire.gate g ∈ args C h)
    (hw : w.rank ≤ g.val) (he : ∀ x, traceAt C x (.gate g) = traceAt C x w) : False := by
  obtain ⟨u,hu⟩ := bh.pair e
  have p : Pair C h u (.gate g) := by
    by_cases h : u = .gate g
    · subst u;exact hu
    exact bh.both hu.right e h
  apply p.no_shorter hn (z:=w) (Nat.lt_succ_of_le hw)
  intro x
  rw [p.eval,he x]

end QGCT.Quantum.Surplus
