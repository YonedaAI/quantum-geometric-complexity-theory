module

public import QGCT.Resolution.Tail

/-!
# A unit probe works at all lengths once the prefix stops
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor

open QGCT.Uniform QGCT.Uniform.Level QGCT.Comparison
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Spectral QGCT.Interferometer QGCT.Tomography

namespace QGCT.Resolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open QGCT.Torsion (Meets stream)

variable (f : ℕ → Circle) {s : Bool} {i n d : ℕ}

theorem covered (h : ¬ Meets (stream s i) (2*n+1) d) (v : Word) :
    ∃ j : Fin d, clip f s i n v = f j.val := by
  rw [clip]
  split
  next hv =>
    have hl : level s i v < d := by
      by_contra! he
      exact h ⟨index v,by omega,by rwa [stream,word_index]⟩
    exact ⟨⟨_,hl⟩,rfl⟩
  have hp : 0 < d := Nat.pos_of_ne_zero fun hh =>
    h ⟨0,by omega,hh.le.trans (Nat.zero_le _)⟩
  exact ⟨⟨_,hp⟩,rfl⟩

theorem economy (h : ¬ Meets (stream s i) (2*n+1) (d/2)) :
    Global (signal (clip f s i n)) d := by
  let z := clip f s i n
  let a (j : Fin (d/2)) := if hj : f j.val ∈ Set.range z then Classical.choose hj else []
  have ha : ∀ v, ∃ j, z v = z (a j) := by
    intro v
    obtain ⟨j,hj⟩ := covered f h v
    have hx : f j.val ∈ Set.range z := ⟨v,hj⟩
    refine ⟨j,hj.trans ?_⟩
    rw [show a j = Classical.choose hx by unfold a; rw [dite_eq_left hx]]
    exact (Classical.choose_spec hx).symm
  exact ((selection z).rigidity d).mpr
    ((((selection z).rigidity _).mp (compress z a ha)).mono (by omega))

def FitsAt (s : Bool) (i n d : ℕ) :=
  ∃ (B : Experiment (Register d)) (x : Register d),
    Close (device (phases s i)) B (input ()) x (tol n) (window n)

def Admits (z : Word → Circle) (d : ℕ) (ε : ℝ) :=
  ∃ (B : Experiment (Register d)) (x : Register d), ‖x‖ = 1 ∧
    ∀ N, Close (device z) B (input ()) x ε N

theorem sufficient (h : ¬ Meets (stream s i) (2*n+1) (d/2)) :
    Admits (f ∘ level s i) d (tol n) := by
  obtain ⟨B,x,hx⟩ := economy f h
  refine ⟨B,x (),?_,?_⟩
  · have he : table B x () () [] = signal (clip f s i n) () () [] := by rw [hx]
    rw [signal,Tomography.table,Tomography.table,run,run,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
      input,unit_state] at he
    norm_cast at he
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using he)
  intro N w _
  change ‖signal (f ∘ level s i) () () w - table B x () () w‖ ≤ tol n
  rw [hx]
  exact accurate _ _ _ _ _

def FitsAll (s : Bool) (i n d : ℕ) := Admits (phases s i) d (tol n)

theorem fits_iff : FitsAt s i n d ↔ ¬ Meets (stream s i) (2*n+1) (d/2) := by
  constructor
  · rintro ⟨B,x,h⟩ hm
    have hl := required hm h
    simp [Register] at hl
    omega
  intro h
  obtain ⟨B,x,_,he⟩ := sufficient point h
  exact ⟨B,x,he _⟩

theorem permanent : FitsAt s i n d ↔ FitsAll s i n d := by
  refine ⟨fun h => sufficient point (fits_iff.mp h),?_⟩
  rintro ⟨B,x,_,he⟩
  exact ⟨B,x,he _⟩

end QGCT.Resolution
