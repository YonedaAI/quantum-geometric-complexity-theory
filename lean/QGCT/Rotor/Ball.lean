module

public import QGCT.Rotor.Compress

/-!
# Two alternating words per positive length

The span of the states reached up to depth L has dimension at most
the number of inputs times 2L+1, regardless of ambient dimension.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Rotor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {I : Type*} (A : Experiment E)

def ray (x : E) : Bool → ℕ → E
  | _, 0 => x
  | b, n+1 => A.op b (ray x (!b) n)

theorem alternate (x : E) (w : List Bool) :
    ∃ (n : ℕ) (b : Bool), n ≤ w.length ∧ run A x w = ray A x b n := by
  induction w with
  | nil => exact ⟨0,false,le_rfl,rfl⟩
  | cons b w ih =>
    obtain ⟨n,c,hn,he⟩ := ih
    rw [run,he,List.length_cons]
    cases n with
    | zero => exact ⟨1,b,by omega,rfl⟩
    | succ n =>
      by_cases h : c = b
      · subst c
        rw [ray,A.twice]
        exact ⟨n,!b,by omega,rfl⟩
      have hh : c = !b := by cases b <;> cases c <;> simp_all
      subst c
      exact ⟨n+2,b,by omega,rfl⟩

variable (v : I → E)

def slot (x : E) (i : ℕ) := ray A x (decide (i%2 = 0)) ((i+1)/2)

def ball (L : ℕ) :=
  Submodule.span ℂ (Set.range (fun p : I × Fin (2*L+1) => slot A (v p.1) p.2))

instance finite_ball [Fintype I] (L : ℕ) : FiniteDimensional ℂ (ball A v L) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem ball_bound [Fintype I] (L : ℕ) :
    finrank ℂ (ball A v L) ≤ Fintype.card I * (2*L+1) := by
  have h := Fintype.card_range_le (fun p : I × Fin (2*L+1) => slot A (v p.1) p.2)
  rw [Fintype.card_prod,Fintype.card_fin] at h
  exact (finrank_span_le_card _).trans (by rw [Set.toFinset_card]; exact h)

theorem slot_mem {L k : ℕ} (i : I) (h : k < 2*L+1) : slot A (v i) k ∈ ball A v L :=
  Submodule.subset_span ⟨(i,⟨k,h⟩),rfl⟩

theorem start_mem (i : I) (L : ℕ) : v i ∈ ball A v L := slot_mem A v (k := 0) i (by omega)

theorem reached {L : ℕ} (i : I) (w : List Bool) (h : w.length ≤ L) :
    run A (v i) w ∈ ball A v L := by
  obtain ⟨n,b,hn,he⟩ := alternate A (v i) w
  rw [he]
  cases n with
  | zero => exact start_mem A v i L
  | succ n =>
    cases b
    · have hh := slot_mem A v (L := L) (k := 2*n+1) i (by omega)
      rwa [slot,show (decide ((2*n+1)%2 = 0)) = false by simp,
        show (2*n+1+1)/2 = n+1 by omega] at hh
    have hh := slot_mem A v (L := L) (k := 2*n+2) i (by omega)
    rwa [slot,show (decide ((2*n+2)%2 = 0)) = true by simp,
      show (2*n+2+1)/2 = n+1 by omega] at hh

end QGCT.Rotor
