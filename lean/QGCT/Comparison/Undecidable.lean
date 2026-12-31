module

public import QGCT.Comparison.Transfer
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Rice
import CslibFrontier.Tactic.PolyTime

/-!
# A promise gap even with polynomially computable local entries

A fixed comparison generator and one uniform polynomial-time family
of projections suffice. Every member has commutator norm and essential
norm both zero or both one. Deciding which value occurs would decide
halting on an empty input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

namespace QGCT.Comparison

open Turing.MultiTapeTM.Universal

def seen (d : Word) (n : ℕ) :=
  (List.range n).any fun t => (universal (decodeDesc d, [], t)).2

def triggered (i : ℕ) (d w : Word) := seen d (time w.tail) && bit i w

def live (i : ℕ) (d : Word) := {w | triggered i d w = true}

theorem triggered_poly (i : ℕ) :
    ComputableInPolyTime (fun p : Word × Word => triggered i p.1 p.2)
      (encProd encBits encBits) encBool := by
  have hp := bit_poly i
  polytime [triggered,seen,time]

theorem live_poly (i : ℕ) (d : Word) : live i d ∈ P encBits :=
  mem_P.mpr ⟨triggered i d,by
    have hp := bit_poly i
    polytime [triggered,seen,time],fun _ => Iff.rfl⟩

variable {d : Word} {i : ℕ}

theorem seen_iff (n : ℕ) :
    seen d n = true ↔ ∃ t < n, (simulate (decodeDesc d) [] t).2 = true := by
  simp [seen,universal]

theorem not_seen (h : ¬(decodeDesc d).Halts []) (n : ℕ) : seen d n = false := by
  rw [Bool.eq_false_iff,ne_eq,seen_iff]
  exact fun ⟨t,_,ht⟩ => h ⟨t,ht⟩

theorem always_seen (h : (decodeDesc d).Halts []) :
    ∀ᶠ t in atTop, seen d t = true := by
  obtain ⟨m,hm⟩ := h
  filter_upwards [eventually_gt_atTop m] with t ht
  exact (seen_iff _).mpr ⟨m,ht,hm⟩

theorem never (i : ℕ) (s : Bool) (h : ¬(decodeDesc d).Halts []) :
    probe s (detect (live i d)) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext w
  simp [probe_apply,detect_value,live,triggered,not_seen h]

theorem active {A : Set Word} (hi : Decides i A) (h : (decodeDesc d).Halts []) :
    Reliable A (detect (live i d)) := by
  have he (w : Word) (hb : seen d (time w.tail) = true) :
      (detect (live i d)).value w = (detect (mask i)).value w := by
    simp [detect_value,live,triggered,hb,mask]
  constructor
  · intro w
    by_cases hb : seen d (time w) = true
    · unfold reports
      rw [he (false :: w) hb,he (true :: w) hb]
      exact hi.reliable.safe w
    left
    simp [detect_value,live,triggered,hb]
  intro x y k
  filter_upwards [always_seen h,hi.reliable.ready x y k] with t ht hm
  have hc (b : Bool) : seen d (time (b :: encode x y k t).tail) = true := by
    simpa using ht
  rw [reports,he _ (hc false),he _ (hc true)]
  exact hm

theorem binary (hi : Decides i diagonal) (s : Bool) (d : Word) :
    (probe s (detect (live i d)) = 0 ∧ ¬(decodeDesc d).Halts []) ∨
    (essential (probe s (detect (live i d))) = 1 ∧
      ‖probe s (detect (live i d))‖ = 1 ∧ (decodeDesc d).Halts []) := by
  by_cases h : (decodeDesc d).Halts []
  · have hh := diagonal_control (active hi h) s
    exact Or.inr ⟨hh,le_antisymm (probe_le _ _) (hh.symm.le.trans (essential_le_norm _)),h⟩
  exact Or.inl ⟨never i s h,h⟩

theorem impossible (hi : Decides i diagonal) (s : Bool) :
    ¬IsDecidable {d | (1:ℝ)/2 < ‖probe s (detect (live i d))‖} encBits := by
  have he : {d | (1:ℝ)/2 < ‖probe s (detect (live i d))‖} =
      {d | (decodeDesc d).Halts (([] : Word).map eBit)} := by
    ext d
    rcases binary hi s d with ⟨hz,hn⟩|⟨_,hu,h⟩
    · norm_num [hz,hn]
    norm_num [hu,h]
  rw [he]
  exact not_isDecidable_halts _

theorem promise :
    ∃ i, ComputableInPolyTime (fun p : Word × Word => triggered i p.1 p.2)
        (encProd encBits encBits) encBool ∧
      ∀ s, (∀ d, probe s (detect (live i d)) = 0 ∨
        essential (probe s (detect (live i d))) = 1) ∧
        ¬IsDecidable {d | (1:ℝ)/2 < ‖probe s (detect (live i d))‖} encBits := by
  obtain ⟨i,hi⟩ := indexed (isDecidable_of_mem_EXP (E_subset_EXP diagonal_E))
  refine ⟨i,triggered_poly i,fun s => ⟨fun d => ?_,impossible hi s⟩⟩
  exact (binary hi s d).imp And.left And.left

end QGCT.Comparison
