module

public import QGCT.Rotor.Ball
public import Mathlib.Data.ZMod.Basic

/-!
# A sharp example from a ring of sites

The two reflections are permutations. Starting at the origin, the
two alternating words of length n reach the sites n and -n.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Rotor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace RingWalk

variable {I : Type*} [Fintype I] (L : ℕ)

abbrev Position (I : Type*) (L : ℕ) := I × ZMod (2*L+1)
abbrev Space (I : Type*) [Fintype I] (L : ℕ) := EuclideanSpace ℂ (Position I L)

def turn (b : Bool) (x : Position I L) : Position I L :=
  (x.1,(if b then 1 else -1)-x.2)

omit [Fintype I] in
theorem involution (b : Bool) : Function.Involutive (turn (I := I) L b) := by
  rintro ⟨i,j⟩
  simp [turn]

def flip (b : Bool) : Equiv.Perm (Position I L) :=
  ⟨turn L b,turn L b,involution L b,involution L b⟩

def action (b : Bool) : Space I L ≃ₗᵢ[ℂ] Space I L :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (flip L b)

theorem inverse (b : Bool) : (action (I := I) L b).symm = action L b := by
  rw [action,LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

def walk : Experiment (Space I L) where
  op b := (action L b).toLinearIsometry
  twice b v := by
    have h := (action L b).symm_apply_apply v
    rw [inverse] at h
    exact h

def delta (i : I) (j : ZMod (2*L+1)) : Space I L :=
  PiLp.single 2 (i,j) (1:ℂ)

def seeds (i : I) := delta L i 0

theorem move (b : Bool) (i : I) (j : ZMod (2*L+1)) :
    (walk L).op b (delta L i j) = delta L i ((if b then 1 else -1)-j) := by
  exact LinearIsometryEquiv.piLpCongrLeft_single (flip L b) (i,j) (1:ℂ)

theorem trace_ray (i : I) (n : ℕ) (b : Bool) :
    ray (walk L) (seeds L i) b n = delta L i (if b then (n : ZMod (2*L+1)) else -n) := by
  induction n generalizing b with
  | zero => simp [ray,seeds]
  | succ n ih =>
    rw [ray,ih,move]
    cases b <;> simp <;> congr 1 <;> ring

theorem covered (j : ZMod (2*L+1)) :
    ∃ n ≤ L, ∃ b : Bool, (if b then (n : ZMod (2*L+1)) else -n) = j := by
  by_cases h : j.val ≤ L
  · exact ⟨j.val,h,true, ZMod.natCast_zmod_val j⟩
  have hj := j.val_lt
  refine ⟨2*L+1-j.val,by omega,false,?_⟩
  change -((↑(2*L+1-j.val):ZMod (2*L+1))) = j
  rw [Nat.cast_sub hj.le,ZMod.natCast_self,ZMod.natCast_zmod_val,zero_sub,neg_neg]

end RingWalk
end QGCT.Rotor
