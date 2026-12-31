module

public import QGCT.Tomography.Alternatives

/-!
# For a graded probe any saving at a finite horizon is permanent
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

variable {I : Type*} [Fintype I] {m : Data I} {N d e : ℕ}

def Global (m : Data I) (d : ℕ) :=
  ∃ (A : Experiment (Register d)) (x : I → Register d), table A x = m

omit [Fintype I] in
theorem Global.possible (h : Global m d) (N : ℕ) : Possible m N d := by
  obtain ⟨A,x,rfl⟩ := h
  exact ⟨A,x,fits A x N⟩

theorem Possible.widen (h : Possible m N d) (he : d ≤ e) : Possible m N e := by
  obtain ⟨L,rfl|rfl⟩ : ∃ L, N = 2*L ∨ N = 2*L+1 := ⟨N/2,by omega⟩
  · obtain ⟨hc,hp,hr⟩ := even.mp h
    exact even.mpr ⟨hc,hp,hr.trans he⟩
  obtain ⟨hc,hp⟩ := odd.mp h
  exact odd.mpr ⟨hc,fun b => ⟨(hp b).1,(hp b).2.trans he⟩⟩

variable {A : Experiment E} {x : Unit → E}

theorem Graded.saving (h : Graded (table A x)) (N : ℕ) :
    Possible (table A x) N N ↔ Determines A x N := by
  obtain ⟨L,rfl|rfl⟩ : ∃ L, N = 2*L ∨ N = 2*L+1 := ⟨N/2,by omega⟩
  · rw [even,h.recognize,even_rank]
    have hh := even.mp (cap A x (2*L))
    exact ⟨fun he => he.2.2,fun he => ⟨hh.1,hh.2.1,he⟩⟩
  rw [odd,← h.paired,h.recognize]
  have hh := odd.mp (cap A x (2*L+1))
  constructor
  · intro he
    have h₁ := (he.2 true).2
    rw [odd_rank,h.leg] at h₁
    omega
  intro he
  refine ⟨hh.1,fun b => ⟨(hh.2 b).1,?_⟩⟩
  rw [odd_rank,h.leg]
  omega

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem Graded.identifies (h : Graded (table A x)) (hd : Determines A x N)
    {B : Experiment F} {y : Unit → F} (he : Fits (table A x) N B y) :
    table A x = table B y := by
  obtain ⟨L,rfl|rfl⟩ : ∃ L, N = 2*L ∨ N = 2*L+1 := ⟨N/2,by omega⟩
  · cases L with
    | zero =>
      have hf := odd_unique.mp ((h.paired 0).mp hd)
      have hz := initial.mp hd
      apply hf.forces
      intro i j w _
      have hh := he i i [] le_rfl
      have hy : y i = 0 := by
        change ⟪y i,y i⟫_ℂ = ⟪x i,x i⟫_ℂ at hh
        rw [hz,inner_zero_left] at hh
        exact inner_self_eq_zero.mp hh
      simp [table,hz,hy]
    | succ L => exact (even_unique.mp hd).forces he
  exact (odd_unique.mp hd).forces he

theorem Graded.rigidity (h : Graded (table A x)) (N : ℕ) :
    Global (table A x) N ↔ Determines A x N := by
  refine ⟨fun he => (h.saving N).mp (he.possible N),fun hd => ?_⟩
  obtain ⟨B,y,he⟩ := (h.saving N).mpr hd
  exact ⟨B,y,(h.identifies hd he).symm⟩

theorem Graded.compression (h : Graded (table A x)) (N d : ℕ) :
    Possible (table A x) N d ↔ N < d ∨ Global (table A x) d := by
  constructor
  · rintro ⟨B,y,he⟩
    rcases lt_or_ge N d with hh|hh
    · exact Or.inl hh
    exact Or.inr ((h.rigidity d).mpr ((h.saving d).mp ⟨B,y,he.cut hh⟩))
  rintro (hl|hg)
  · exact (cap A x N).widen (by rw [Fintype.card_unit,one_mul]; omega)
  exact hg.possible N

end QGCT.Tomography
