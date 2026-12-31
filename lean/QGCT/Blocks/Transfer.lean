module

public import QGCT.Blocks.Stability

/-!
# Transfer from one pair of Frobenius observables

Each component is a pair on the same cyclic extension of degree six.
Taking words before evaluating the components couples all levels.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter
open scoped Classical
open QGCT.Spectral QGCT.Comparison

open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform

open QGCT.Torsion Module

namespace QGCT.Blocks

open QGCT.Langlands.Arithmetic QGCT.Frobenius

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

def pair (s : Bool) (i : ℕ) : Pair := fun b d =>
  if b then (label k p s i d (frob k p 6)).val else (Torsion.clock k p (frob k p 6)).val

def finitePair (s : Bool) (i M : ℕ) : Pair := fun b d =>
  if b then (parameterAt s i M d k p (frob k p 6)).val else (Torsion.clock k p (frob k p 6)).val

variable (s : Bool) (i M : ℕ)

theorem pair_eq : pair k p s i = clocks (reading s i) := by
  funext b d
  cases b <;> simp [pair,label,Torsion.clock,parameter_frob] <;> rfl

theorem finite_pair_eq : finitePair k p s i M = clocks (approx (stream s i) M) := by
  funext b d
  cases b <;> simp [finitePair,Torsion.clock,parameter_frob,frob_at] <;> rfl

def Maximal := ∀ L, size (pair k p s i) L = 2*L+1

variable {i} {A : Set Word}

theorem eventually_exact (hi : Decides i A) (L : ℕ) :
    ∀ᶠ N in atTop, size (finitePair k p s i N) L = size (pair k p s i) L := by
  simp only [pair_eq,finite_pair_eq]
  exact stable s hi L

theorem equivalent (hi : Decides i A) :
    Maximal k p s i ↔ ¬Easy s A := by
  rw [Maximal,pair_eq]
  exact growth_iff s hi

theorem local_transfer (D : Description) (hi : Decides i D.language) (d : ℕ) :
    (frequency d ∈ Shift.lowBand D s ↔ size (pair k p s i) (2*(d+1)) = 4*(d+1)+1) ∧
    (size (pair k p s i) (2*(d+1)) = 4*(d+1)+1 ↔
      ∃ N, FreeAt s i N d k p) ∧
    ((∃ N, FreeAt s i N d k p) ↔ Infinite (Torsion.joint k p s i d)) ∧
    (Infinite (Torsion.joint k p s i d) ↔ Detects (paired s i d k p)) := by
  obtain ⟨hl,hp,_⟩ := Torsion.transfer k p D hi s d
  have hb := band_iff (d := d) k p hi s
  have hw := witness (d := d) s k p hi
  rw [pair_eq]
  have ht := exact_test s hi d
  exact ⟨hl.trans (ht.trans hb).symm,ht.trans hw.symm,hw.trans hb,hp⟩

theorem binary_growth :
    ∃ (C : Cycle) (i : ℕ), Decides i C.verifier.language ∧
      (P encBits ≠ NP encBits ↔ Maximal (ZMod 2) 2 false i) ∧
      (Maximal (ZMod 2) 2 false i ↔ activated (ZMod 2) 2 false i) ∧
      (Maximal (ZMod 2) 2 false i ↔ Rates.Free (correlation false i)) := by
  obtain ⟨C,i,hi,_⟩ := binary
  have h := equivalent (ZMod 2) 2 false hi
  exact ⟨C,i,hi,(not_congr C.easy_iff.symm).trans h.symm,
    h.trans (activated_iff _ _ hi _).symm,h.trans (hi.affine false)⟩

end QGCT.Blocks
