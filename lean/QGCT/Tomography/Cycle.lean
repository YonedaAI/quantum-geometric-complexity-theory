module

public import QGCT.Tomography.Stationary

/-!
# Cyclic permutation experiments with only one growing branch
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Tomography

open QGCT.Rotor Matrix
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Necklace

variable (d : ℕ)

abbrev Site (d : ℕ) := ZMod (d+1)
abbrev Space (d : ℕ) := EuclideanSpace ℂ (Site d)

def step (b : Bool) (p : Site d) : Site d := (if b then 1 else 0) - p

theorem twice (b : Bool) : Function.Involutive (step d b) := fun p => by simp [step]

def perm (b : Bool) : Equiv.Perm (Site d) := ⟨_,_,twice d b,twice d b⟩

def act (b : Bool) : Space d ≃ₗᵢ[ℂ] Space d :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (perm d b)

def walk : Experiment (Space d) where
  op b := (act d b).toLinearIsometry
  twice b v := by
    have he : (act d b).symm = act d b := by
      rw [act,LinearIsometryEquiv.piLpCongrLeft_symm]
      rfl
    have h := (act d b).symm_apply_apply v
    rwa [he] at h

def e (p : Site d) : Space d := PiLp.single 2 p (1:ℂ)
def seed (_ : Unit) := e d 0

theorem walks (b : Bool) (p : Site d) :
    (walk d).op b (e d p) = e d (step d b p) :=
  LinearIsometryEquiv.piLpCongrLeft_single (perm d b) p (1:ℂ)

theorem waits : Stationary (walk d) (seed d) :=
  ⟨false,fun _ => by simp [seed,walks,step]⟩

theorem spans {L : ℕ} (h : Flat (walk d) (seed d) L) :
    ball (walk d) (seed d) L = ⊤ := by
  have visit (k : ℕ) : e d k ∈ ball (walk d) (seed d) L := by
    induction k with
    | zero =>
      rw [Nat.cast_zero]
      exact start_mem (walk d) (seed d) () L
    | succ k ih =>
      have hx := h.stable true (h.stable false ih)
      rw [walks,walks] at hx
      simpa [step,add_comm] using hx
  let B := PiLp.basisFun 2 ℂ (Site d)
  apply top_unique
  rw [← B.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  rw [show B = PiLp.basisFun 2 ℂ (Site d) by rfl,PiLp.basisFun_apply]
  have he := visit p.val
  rwa [ZMod.natCast_zmod_val] at he

theorem dimension : finrank ℂ (Space d) = d+1 := by
  rw [finrank_euclideanSpace,ZMod.card]

theorem grows {L : ℕ} (hl : L < d) : ¬ Flat (walk d) (seed d) L := by
  intro h
  have hh := (waits d).rank L
  rw [spans d h,finrank_top,dimension,Fintype.card_unit,one_mul] at hh
  omega

theorem not_yet {L : ℕ} (hl : L < d) :
    ¬ Determines (walk d) (seed d) (2*(L+1)) :=
  fun h => grows d hl (odd_unique.mp (((waits d).same_horizon L).mp h))

end Necklace

end QGCT.Tomography
