module

public import QGCT.Uniform.Oscillation

/-!
# The metric content of the universal commutator

A finite readout uses finitely many uniform polynomial-time tests
followed by a table of rational values. Its precision is fixed before
the tests are chosen. No computable dependence on precision is asserted.
The best uniform error is half the essential norm.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter Set

namespace QGCT.Uniform.Reading

def FiniteReadout (g : Word → ℚ) : Prop :=
  ∃ b : ℕ → Set Word, (∀ i, b i ∈ P encBits) ∧
    ∃ n : ℕ, ∀ x y, Same b n x y → g x = g y

def Errors (f : Reading) : Set ℝ :=
  {a | ∃ g, FiniteReadout g ∧ ∀ x, |f.value x - (g x:ℝ)| ≤ a}

def radius (f : Reading) := sInf f.Errors

variable (f : Reading) (U : Universal) {a : ℝ}

theorem errors_nonempty : f.Errors.Nonempty := by
  refine ⟨1,fun _ => 0,⟨fun _ => ∅,fun _ => empty_mem_P,0,fun _ _ _ => rfl⟩,?_⟩
  intro x
  simpa [abs_of_nonneg (f.lo x)] using f.hi x

theorem errors_bdd : BddBelow f.Errors := by
  refine ⟨0,?_⟩
  rintro a ⟨g,_,h⟩
  exact (abs_nonneg _).trans (h [])

theorem lower (h : a ∈ f.Errors) : essential (f.commutator U.pair) ≤ 2*a := by
  obtain ⟨g,⟨b,hb,n,hg⟩,ha⟩ := h
  refine f.essential_of_oscillation U b hb (n := n) ?_
  intro x y hs
  have hy := ha y
  rw [← hg x y hs] at hy
  linarith only [(abs_le.mp (ha x)).2,(abs_le.mp hy).1]

def classValues (b : ℕ → Set Word) (n : ℕ) (x : Word) : Set ℝ :=
  {r | ∃ y, Same b n x y ∧ f.value y = r}

theorem class_eq {b : ℕ → Set Word} {n : ℕ} {x y : Word} (h : Same b n x y) :
    f.classValues b n x = f.classValues b n y := by
  ext r
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w,fun i hi => (h i hi).symm.trans (hw i hi),rfl⟩
  rintro ⟨w,hw,rfl⟩
  exact ⟨w,fun i hi => (h i hi).trans (hw i hi),rfl⟩

theorem center {b : ℕ → Set Word} {n : ℕ} (h : f.Oscillation b n a) (x : Word) :
    |f.value x - (sInf (f.classValues b n x) + a/2)| ≤ a/2 := by
  have hb : BddBelow (f.classValues b n x) := by
    refine ⟨0,?_⟩
    rintro _ ⟨y,_,rfl⟩
    exact f.lo y
  have h₀ : f.value x ∈ f.classValues b n x := ⟨x,fun _ _ => Iff.rfl,rfl⟩
  have h₁ : f.value x - a ≤ sInf (f.classValues b n x) := by
    apply le_csInf ⟨_,h₀⟩
    rintro _ ⟨y,hy,rfl⟩
    linarith only [h x y hy]
  exact abs_le.mpr ⟨by linarith only [csInf_le hb h₀],by linarith only [h₁]⟩

theorem upper (hf : f.EffectiveCuts) (ha : essential (f.commutator U.pair) < 2*a) :
    a ∈ f.Errors := by
  obtain ⟨b,hb⟩ := (countable_P encBits).exists_eq_range ⟨_,empty_mem_P⟩
  obtain ⟨r,hr,hr'⟩ := exists_between ha
  obtain ⟨n,hn⟩ := f.finite_oscillation U b hb hf hr
  have hp (x : ℝ) := exists_rat_btwn (show x < x + (a-r/2) by linarith only [hr'])
  choose q hq hq' using hp
  let c (x : Word) := sInf (f.classValues b n x) + r/2
  refine ⟨fun x => q (c x),⟨b,fun i => hb.symm ▸ Set.mem_range_self i,n,?_⟩,?_⟩
  · intro x y h
    simp only [c,f.class_eq h]
  intro x
  have hh : |f.value x - c x| ≤ r/2 := f.center hn x
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hh).1,hq' (c x)],
    by linarith only [(abs_le.mp hh).2,hq (c x),hr']⟩

theorem metric_identity (hf : f.EffectiveCuts) :
    essential (f.commutator U.pair) = 2*f.radius := by
  have h₁ : essential (f.commutator U.pair) / 2 ≤ f.radius := by
    apply le_csInf f.errors_nonempty
    intro b hb
    linarith only [f.lower U hb]
  have h₂ : f.radius ≤ essential (f.commutator U.pair) / 2 := by
    apply le_of_forall_gt
    intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between ha
    exact lt_of_le_of_lt (csInf_le f.errors_bdd (f.upper U hf (by linarith only [hb]))) hb'
  linarith only [h₁,h₂]

theorem compact_iff_radius (hf : f.EffectiveCuts) :
    IsCompactOperator (f.commutator U.pair) ↔ f.radius = 0 := by
  rw [compact_iff,f.metric_identity U hf]
  simp

end QGCT.Uniform.Reading
