module

public import QGCT.Window.Readout
public import QGCT.GeometricComplexity.EquationDegree

/-!
# A linear-degree equation common to every translated comparison
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Window

open Cslib Cslib.Complexity Cslib.Encoding Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Batch QGCT.Masking QGCT.Moments QGCT.Voting

variable {n m q s : ℕ} {f : BooleanFunction n} {H : BooleanFunction n → Prop}

open QGCT.GeometricComplexity.Orbit

abbrev Mark (m : ℕ) := Matrix (Option (Fin m)) (Option (Fin m)) ℂ

def target (m : ℕ) : Mark m := Phase.pointed (fun _ => true)

theorem target_rank (m : ℕ) : (target m).rank = m+1 := by
  rw [target,Phase.rank_pointed,all_count]

def family (D : Probe n m) (H : BooleanFunction n → Prop) : Set (Mark m) :=
  {A | ∃ g, H g ∧ ∃ a, Phase.pointed (flags D g a) = A}

/-- One fixed minor works for the complete low-rank part of the
ambient matrix space, without knowledge of the labels or the class. -/
theorem common_minor (m : ℕ) :
    ∃ i : Fin (tagCut m) ↪ Option (Fin m),
      atMatrix (target m) (minor i i) = 1 ∧ (minor i i).totalDegree ≤ tagCut m ∧
      ∀ A : Mark m, A.rank < tagCut m → Vanishes (minor i i) A := by
  have hu : tagCut m ≤ (target m).rank := (tag_le m).trans_eq (target_rank m).symm
  obtain ⟨i,hi⟩ := pointed_minor (fun _ : Fin m => true) hu
  exact ⟨i,hi,minor_degree _ _,fun _ h => minor_vanishes _ _ h⟩

def EquationTest (m : ℕ) (f : BooleanFunction n) (H : BooleanFunction n → Prop) : Prop :=
  ∃ z : Fin m → BitString n, ∃ p : Equation (Option (Fin m)), p.totalDegree ≤ tagCut m ∧
    Separates (family (labelled f z) H) (target m) p

theorem rank_iff_equation : Witness rankTest m f H ↔ EquationTest m f H := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨i,hi,hd,he⟩ := common_minor m
    refine ⟨z,minor i i,hd,?_,by rw [hi]; exact one_ne_zero⟩
    rintro _ ⟨g,hg,a,rfl⟩
    exact he _ (hz g hg a)
  rintro ⟨z,p,hp,hs⟩
  have hne : p ≠ 0 := by intro he; apply hs.2; rw [he,map_zero]
  refine ⟨z,fun g hg a => ?_⟩
  exact ((hs.1 _ ⟨g,hg,a,rfl⟩).degree hne).trans_le hp

theorem exclusion (h : EquationTest m f H) :
    ∃ z : Fin m → BitString n, target m ∉ hull (family (labelled f z) H) := by
  obtain ⟨z,p,_,hp⟩ := h
  exact ⟨z,fun hh => hp.2 (hh p hp.1)⟩

theorem equation_criterion :
    (¬ NP encBits ⊆ PPolyOn encBits) ↔
      ∃ D : Description, ∀ d t : ℕ, ∃ n ≥ t, EquationTest (tests n 2 (circuitBits n (n^d)))
        (D.language.slice n) (Small (n^d)) := by
  rw [reliable_rank.np_criterion]
  simp_rw [Ordinary,rank_iff_equation]
end QGCT.Window
