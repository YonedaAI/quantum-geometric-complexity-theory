module

public import QGCT.Quantum.UniversalExtension

/-!
# All changed sites form a connected set simultaneously on every pair of input words
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {n m k l d s : ℕ}
    {p : Program signature n k} {q : Program signature n l}
    {r : Program signature n m}
    {X Y Z : Type}

open QGCT.Quantum.Echo

variable {C : Circuit signature n 1} {x y : BitString n}
    {A : Finset (Site C)} {a b : Site C}

/-- No coherent cut splits active sites, including internal wire occurrences.
This is independent of the computed function and of any selected input family. -/
def UniversalCrossing (C : Circuit signature n 1) :=
  ∀ x y, ∀ a b : Site C, value C x a ≠ value C y a → value C x b ≠ value C y b →
    ∀ A : Finset (Site C), a ∈ A → b ∉ A →
      ∃ u ∈ A, ∃ v ∈ (venue C).near u, v ∉ A ∧
        value C x u ≠ value C y u ∧ value C x v ≠ value C y v

lemma splice_site (hc : Coherent C A x y) (v : Site C) :
    value C (mix (Echo.splitAt C A) x y) v = select C A x y v :=
  (hc.trace (source C v)).trans (hc.copied rfl)

theorem Overlap.crossing (h : Overlap C.program) : UniversalCrossing C := by
  intro x y a b ha hb A h₁ h₂
  by_contra hn
  have hc : Coherent C A x y := by
    intro u hu v hv h₃ h₄
    exact by_contra fun e => hn ⟨u,hu,v,hv,e,h₃,h₄⟩
  let z := mix (Echo.splitAt C A) x y
  have hx : x ≠ z := by
    intro e
    have hm : value C z b = value C y b := (splice_site hc b).trans (ite_eq_right h₂)
    exact hb ((congrArg (fun t => value C t b) e).trans hm)
  have hy : y ≠ z := by
    intro e
    have hm : value C z a = value C x a := (splice_site hc a).trans (ite_eq_left h₁)
    exact ha (hm.symm.trans (congrArg (fun t => value C t a) e.symm))
  obtain ⟨w,hu,hv⟩ := h x z y z hx hy
  have he := hc.trace w
  by_cases hw : Sum.inl w ∈ A
  · exact hu (he.trans (ite_eq_left hw)).symm
  exact hv (he.trans (ite_eq_right hw)).symm

lemma UniversalCrossing.paired (h : UniversalCrossing C)
    {J : Type} {f : BooleanFunction n} (T : Test f J) (hp : Pulse.Paired T) :
    Crosses (venue C) (raw C ∘ T.left) (raw C ∘ T.right) (T.records C) := by
  intro x y i hi
  obtain ⟨ha,hb⟩ := Parity.both_change hp hi
  exact h (T.row x) (T.row y) _ _ ha hb


end QGCT.Quantum.Universal
