module

public import QGCT.Control.Inverse
public import QGCT.Rotor.Transfer

/-!
# Bounded transfer from charged qubit gates to finite Frobenius words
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

open QGCT.Torsion

namespace QGCT.Control

open QGCT.Frobenius

variable (s : Bool) (i d n : ℕ)
variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

def Crosses := Achieves (reading s i d) (cutoff d n)

theorem finite_transfer :
    (Crosses s i d n ↔ FreeAt s i (2*n+1) d k p) ∧
    (Crosses s i d n ↔ Universal (finiteSet s i (2*n+1) d k p)) ∧
    (Crosses s i d n ↔
      Blocks.size (Blocks.finitePair k p s i (2*n+1)) (2*(d+1)) = 4*(d+1)+1) := by
  have hw : Crosses s i d n ↔ FreeAt s i (2*n+1) d k p := by
    rw [Crosses,calibrated,free_at,Meets]
  refine ⟨hw,hw.trans (finite_control _ _ _ _ _ _).symm,?_⟩
  rw [Crosses,calibrated,Blocks.meets_iff,Blocks.finite_pair_eq,Blocks.finite_dimension]
  omega

variable {i} {A : Set Word}

theorem some_budget (hi : Decides i A) :
    (∃ n, Crosses s i d n) ↔ d ∈ band s i := by
  simp only [Crosses,calibrated]
  constructor
  · rintro ⟨n,j,_,h⟩
    exact hi.initial (Set.mem_range_self _) h
  rintro ⟨w,rfl⟩
  exact ⟨index w,index w,by omega,by rw [stream,word_index]⟩

theorem observed (s : Bool) (i d n : ℕ) (hd : 0 < d) (hc : Crosses s i d n) :
    2^delay d ≤ 2*n+1 ∧ 2^(2^delay d-1) * d.factorial ≤ cutoff d n * 2^d := by
  obtain ⟨a,ha,he⟩ := (calibrated s i d n).mp hc
  have hl := late hd he
  refine ⟨by omega,factorial_cost s i (fun b hb => ?_) hc⟩
  by_contra! hh
  have hi := late hd hh
  omega

def every (s : Bool) (i : ℕ) := ∀ d, ∃ n, Crosses s i d n

theorem binary_meter :
    ∃ (C : Cycle) (i : ℕ), Decides i C.verifier.language ∧
      (P encBits ≠ NP encBits ↔ every false i) ∧
      (every false i ↔ allControls (ZMod 2) 2 false i) ∧
      (every false i ↔ Blocks.Maximal (ZMod 2) 2 false i) ∧
      (every false i ↔ Rotor.Saturated false i) := by
  obtain ⟨C,i,hi,hc,ht,hu⟩ := binary_control
  have he : every false i ↔ allControls (ZMod 2) 2 false i :=
    forall_congr' fun d => (some_budget false d hi).trans (detect false d _ _ hi).symm
  have hh := (he.trans hu).trans (activated_iff (ZMod 2) 2 hi false)
  exact ⟨C,i,hi,(hc.trans ht).trans he.symm,he,hh.trans (Blocks.equivalent _ _ _ hi).symm,
    hh.trans ((Rotor.linear_probe false hi).trans (Rotor.equivalent false hi)).symm⟩

end QGCT.Control
