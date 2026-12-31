module

public import QGCT.Jets.Robust

/-!
# Finite frequency prefixes with bounded errors
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

open QGCT.Spectral QGCT.Jets
open scoped Topology

namespace QGCT.Comparison


open QGCT.Jets.Index

def readings (s : Bool) (i M n : ℕ) :=
  ∑ j ∈ Finset.range M, mass j * sample s i j ^ n

def Accurate (s : Bool) (i M : ℕ) (v : ℕ → ℝ) :=
  ∀ j ≤ M, |v j - readings s i M j| ≤ Index.step M

theorem accurate (s : Bool) (i M : ℕ) : Accurate s i M (correlation s i) := by
  intro j _
  have he := (data s i).error M j
  simp only [cut_eq,Set.mem_Icc] at he
  simp only [correlation,measured,Complex.ofReal_re,readings,abs_of_nonneg he.1]
  exact he.2

def RobustReadout (s : Bool) (i : ℕ) :=
  ∀ {d : ℕ} (q : Fin d → Rule), LinearIndependent ℝ q → ∀ N,
    ∃ t : Fin d → ℕ, (∀ j, N ≤ t j) ∧
      ∀ᶠ M in atTop, ∀ v, Accurate s i M v → Index.step M < |inspection q t v|

theorem robust_readout (s : Bool) (i : ℕ) :
    RobustReadout s i ↔ ¬Indexed (correlation s i) := by
  constructor
  · rintro h ⟨q,hq,he⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 he
    have hi : LinearIndependent ℝ (fun _ : Fin 1 => q) :=
      .of_subsingleton (v := fun _ : Fin 1 => q) 0 hq
    obtain ⟨t,ht,hprec⟩ := h _ hi N
    obtain ⟨M,hM⟩ := hprec.exists
    have hn := hM _ (accurate s i M)
    simp [inspection,hN _ (ht 0)] at hn
    exact (positive_step _).not_gt hn
  intro hu d q hq N
  obtain ⟨t,ht,hprec⟩ := (robust_iff _).2 hu q hq N
  refine ⟨t,ht,?_⟩
  filter_upwards [hprec] with M hM
  intro v hv
  apply hM
  intro j hj
  have h := abs_sub_le (v j) (readings s i M j) (correlation s i j)
  rw [abs_sub_comm (readings s i M j)] at h
  rw [two_mul]
  exact h.trans (add_le_add (hv j hj) (accurate _ _ _ j hj))

theorem cycle_readout (C : Cycle) {i : ℕ} (hi : Decides i C.verifier.language) :
    P encBits ≠ NP encBits ↔ RobustReadout false i :=
  (cycle_indexed C hi).2.trans (robust_readout _ _).symm

end QGCT.Comparison
