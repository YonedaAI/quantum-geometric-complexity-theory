module

public import QGCT.Cycles.BoundaryDimension
public import QGCT.Cycles.SignedArithmetic

/-!
# Sharpness and the arithmetic classification of small presentations
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Signed

open Profiles

variable {I : Type*} [Fintype α] [DecidableEq α]

namespace Boundary

variable {T U V : Finset α} {i j : α} {c a : Weights α} {b : ℤ} {d : ℕ}

open Codim

variable {R : Finset α} {M : Set α → Prop} {n : ℕ}

theorem face_first (hi : i∈R) : FirstMark (covers R) (face i) := by
  refine ⟨⟨i,hi,Set.Subset.rfl⟩,?_⟩
  rintro U hU ⟨j,_,hj⟩
  have he : (face i).card=(face j).card := by simp [face]
  exact Nat.not_le.mpr hU (he.trans_le (card_le_card hj))

theorem triple_exact (hr : R.card=3) :
    Presents (covers R) n ↔ 3*2^(Fintype.card α-3)≤n := by
  have hm := card_le_univ R
  rw [exact_iff (by omega) (card_pos.mp (by omega : 0<R.card)),
    volume,hr,show Nat.choose (3-1) (3/2)=2 by decide]
  omega

theorem triple_not_grouped (hr : R.card=3) :
    ¬ Grouped (covers R) (face i) := by
  have hm := card_le_univ R
  intro hg
  have hc : (face i).card=Fintype.card α-1 := by simp [face]
  have hn : (face i).Nonempty := card_pos.mp (by omega)
  have hl := (triple_exact hr).mp (hg.presents hn le_rfl)
  rw [hc,show Fintype.card α-1-1=Fintype.card α-3+1 by omega,pow_succ] at hl
  have hp : 0<2^(Fintype.card α-3) := by positivity
  omega

theorem sharp (hr : R.card=3) (hi : i∈R) :
    FirstMark (covers R) (face i) ∧ ¬ Grouped (covers R) (face i) ∧
      ∀ n, Presents (covers R) n ↔ 3*2^(face i).card ≤ 4*n := by
  refine ⟨face_first hi,triple_not_grouped hr,fun n => ?_⟩
  have hm := card_le_univ R
  have he : (face i).card=Fintype.card α-3+2 := by
    simp only [face,card_erase_of_mem (mem_univ i),card_univ]
    omega
  rw [triple_exact hr,he,pow_add]
  omega

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable
    {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

omit [DecidableEq α] in
theorem frob_small_iff (ht : FirstMark M T) (h₀ : ¬ M ∅) (hn : 4*n<3*2^T.card) :
    FrobPresents h s M n ↔ 2^(T.card-1)≤n ∧ Grouped M T := by
  rw [frob_iff,ht.small_iff h₀ hn]

theorem frob_sharp (hr : R.card=3) (hi : i∈R) :
    FirstMark (covers R) (face i) ∧ ¬ Grouped (covers R) (face i) ∧
      ∀ n, FrobPresents h s (covers R) n ↔ 3*2^(face i).card ≤ 4*n := by
  simp only [frob_iff]
  exact sharp hr hi

end Boundary

end Signed

end Switching

end QGCT.Cycles
