module

public import QGCT.Rotor.Cycle

/-!
# Exact worst-case state dimension, including parallel probes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Rotor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {I : Type*} (A : Experiment E) (v : I → E) (L : ℕ)

def path (b : Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => b :: path (!b) n

theorem path_length (b : Bool) (n : ℕ) : (path b n).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [path,List.length_cons,ih]

theorem path_eq (b : Bool) (x : E) (n : ℕ) : run A x (path b n) = ray A x b n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [path,run,ray,ih]

theorem ray_mem {n : ℕ} (h : n ≤ L) (b : Bool) (i : I) : ray A (v i) b n ∈ ball A v L := by
  rw [← path_eq]
  exact reached A v i _ ((path_length b n).trans_le h)

namespace RingWalk

variable [Fintype I]

theorem reaches_every (i : I) (j : ZMod (2*L+1)) :
    delta L i j ∈ ball (walk L) (seeds L) L := by
  obtain ⟨n,hn,b,rfl⟩ := covered L j
  rw [← trace_ray]
  exact ray_mem _ _ L hn b i

theorem every : ball (walk L) (seeds (I := I) L) L = ⊤ := by
  let B := PiLp.basisFun 2 ℂ (Position I L)
  apply top_unique
  rw [← B.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  rw [show B = PiLp.basisFun 2 ℂ (Position I L) by rfl,PiLp.basisFun_apply]
  exact reaches_every L i j

theorem sharp :
    finrank ℂ (ball (walk L) (seeds (I := I) L) L) = Fintype.card I * (2*L+1) := by
  rw [every,finrank_top,finrank_euclideanSpace,Fintype.card_prod,ZMod.card]

end RingWalk
end QGCT.Rotor
