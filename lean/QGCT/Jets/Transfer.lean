module

public import QGCT.Jets.Weights

/-!
# From one polynomial-time projection to differential algebra

Either the response satisfies a linear differential equation with
constant coefficients, or even the jets sampled at arbitrarily
sparse negative integers admit no polynomial identity over the reals.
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

def family (s : Bool) (i r : ℕ) := iteratedDeriv r (transform s i)
def discrete (s : Bool) (i : ℕ) (m : ℕ → ℕ) (r n : ℕ) :=
  family s i r (-(m n : ℝ))

theorem discrete_eq (s : Bool) (i : ℕ) (m : ℕ → ℕ) :
    discrete s i m = fun r n => heat (share s i) frequency r (m n) := by
  funext r n
  rw [discrete,family,transform,(law s i).derivatives,jet_sample]

variable {s : Bool} {i : ℕ} {A : Set Word}

theorem Decides.support (hi : Decides i A) (hn : ¬Easy s A) :
    ∀ k, 0 < share s i k := fun k => share_pos.mpr (hi.full hn k)

theorem Decides.linear (hi : Decides i A) (he : Easy s A) :
    ¬LinearIndependent ℝ (family s i) := by
  obtain ⟨_,hK⟩ := hi.share_bound he
  exact (law s i).dependence hK

theorem Decides.differential (hi : Decides i A) (s : Bool) :
    (Easy s A ↔ ¬LinearIndependent ℝ (family s i)) ∧
    (¬Easy s A ↔ AlgebraicIndependent ℝ (family s i)) := by
  have h : ¬Easy s A → AlgebraicIndependent ℝ (family s i) :=
    fun hn => (law s i).differential (hi.support hn)
  exact ⟨⟨hi.linear,fun hn => by by_contra he; exact hn (h he).linearIndependent⟩,
    ⟨h,fun hh he => hi.linear he hh.linearIndependent⟩⟩

theorem Decides.sampled (hi : Decides i A) (s : Bool) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) :
    (Easy s A ↔ ¬LinearIndependent ℝ (discrete s i m)) ∧
    (¬Easy s A ↔ AlgebraicIndependent ℝ (discrete s i m)) := by
  rw [discrete_eq]
  have hl (he : Easy s A) :
      ¬LinearIndependent ℝ (fun r n => heat (share s i) frequency r (m n)) := by
    obtain ⟨_,hK⟩ := hi.share_bound he
    exact (law s i).sampled_dependence hK m
  have h (hn : ¬Easy s A) := (law s i).sparse (hi.support hn) hm
  exact ⟨⟨hl,fun hn => by by_contra he; exact hn (h he).linearIndependent⟩,
    ⟨h,fun hh he => hl he hh.linearIndependent⟩⟩

theorem geometric (D : Description) {i : ℕ} (hi : Decides i D.language) (s : Bool) :
    AlgebraicIndependent ℝ (family s i) ↔ ∀ k, frequency k ∈ Shift.lowBand D s :=
  (hi.differential s).2.symm.trans (Shift.grid_iff D s)

theorem cycle_jets (C : Cycle) {i : ℕ} (hi : Decides i C.verifier.language) :
    (P encBits = NP encBits ↔ ¬LinearIndependent ℝ (family false i)) ∧
    (P encBits ≠ NP encBits ↔ AlgebraicIndependent ℝ (family false i)) ∧
    ∀ m : ℕ → ℕ, Tendsto m atTop atTop →
      (P encBits ≠ NP encBits ↔ AlgebraicIndependent ℝ (discrete false i m)) :=
  ⟨C.easy_iff.symm.trans (hi.differential false).1,
    (not_congr C.easy_iff.symm).trans (hi.differential false).2,fun _ hm =>
    (not_congr C.easy_iff.symm).trans (hi.sampled false hm).2⟩

end QGCT.Comparison
