module

public import QGCT.Alignment.Labels

/-!
# A prescribed coordinate of a unique basis transport is a verifier decision
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Alignment

open Cslib
variable {I : Type*} [LinearOrder I] {o i j : I} {g : I → Bool}

open Complexity Encoding Turing.MultiTapeTM
open Cslib.Circuits.Boolean GeometricComplexity Matrix

variable (D : Description)

/-- Pointwise comparison of the unique label map with the identity at
the distinguished label. An algorithm is given the original x. -/
def moves : Language Bool :=
  {x | route (D.test x) (root _) ≠ root _}

theorem moves_iff (x : List Bool) : x ∈ moves D ↔ x ∈ D.language := by
  rw [D.mem_iff_count,Phase.count_pos]
  exact route_decision (D.test x)

theorem moves_eq : moves D = D.language := Set.ext (moves_iff D)

theorem accepts_iff (x : List Bool) :
    x ∈ D.language ↔
      ∃ j, source (root _) (guard (D.test x)) (root _) j = true := by
  rw [source_root,← Phase.count_pos,label_count,D.mem_iff_count]

theorem unique_alignment (K : Type*) [Field K] (x : List Bool) :
    ∃! U, Aligns K (root _) (guard (D.test x)) U :=
  unique K (guard_empty _)

local instance (priority := high) labelDec {m : ℕ} : DecidableEq (Label m) :=
  (inferInstance : LinearOrder (Label m)).toDecidableEq

theorem exact_rank (K : Type*) [Field K] (x : List Bool)
    {U : GL (Label (D.length.eval x.length)) K}
    (hu : Aligns K (root _) (guard (D.test x)) U) :
    let r := (1 - U.val).rank
    r = Phase.count (D.test x) ∧
    (2 : ℝ) ^ D.length.eval x.length * Phase.born (D.test x) = r ∧
    (x ∈ D.language ↔ 0 < r) := by
  have e := align_rank K (guard_empty _) hu
  dsimp only
  rw [e,label_count,D.mem_iff_count]
  have h := Phase.born_mass (D.test x)
  rw [D.number, Nat.cast_pow, Nat.cast_ofNat] at h
  exact ⟨rfl,h,Iff.rfl⟩

theorem uniform_goal :
    P encBits ≠ NP encBits ↔ ∃ d : Description, moves d ∉ P encBits := by
  have eq (d : Description) :
      {x | (d.phase x).val.trace ≠ (2 : ℂ) ^ d.length.eval x.length} = moves d := by
    rw [moves_eq]
    exact Set.ext fun x => (d.mem_iff_char x).symm
  simp_rw [Description.uniform_target,eq]
  exact Iff.rfl

theorem nonuniform_goal :
    (¬ NP encBits ⊆ PPolyOn encBits) ↔
    ∃ (d : Description) (p : Prices), ¬ PolynomiallyBounded (slicePrice p (moves d)) := by
  rw [← priceSeparation_iff]
  constructor
  · rintro ⟨L,p,hL,hp⟩
    obtain ⟨d,rfl⟩ := (Description.mem_NP_iff L).mp hL
    exact ⟨d,p,by rwa [moves_eq]⟩
  · rintro ⟨d,p,hp⟩
    rw [moves_eq] at hp
    exact ⟨_,p,d.in_NP,hp⟩
end QGCT.Alignment
