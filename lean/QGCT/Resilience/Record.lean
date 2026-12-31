module

public import QGCT.Resilience.Optimal

/-!
# Classical records attain the sharp loss at every boundary dimension
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Resilience

open Matrix QGCT.Holography
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
variable {A W I J E : Type*} [Fintype A] [Fintype W] [Fintype I] [Fintype E]

variable [DecidableEq I] [DecidableEq A]

/-- Copy the complete label to the erased system and a coarse label
to the boundary. Coherence on the two systems jointly is retained. -/
def record (g : I → A) (e : I) : Matrix A I ℂ := Matrix.single (g e) e 1

theorem encodes_record (g : I → A) : Encodes (record g) := by
  unfold Encodes
  ext i j
  rw [Matrix.sum_apply,sum_eq_single_of_mem i (mem_univ _)]
  · simp [record,Matrix.single_apply,Matrix.one_apply]
  intro k _ hk
  simp [record,hk]

omit [Fintype I] in
theorem record_profile (g : I → A) (i : I) :
    profile (record g) i = Matrix.single i i 1 := by
  ext e f
  by_cases he : e = i
  · subst e
    by_cases hf : f = i
    · subst f
      simp [profile,record]
    simp [profile,record,Matrix.mul_apply,Matrix.single_apply,hf,Ne.symm hf]
  simp [profile,record,Matrix.mul_apply,Matrix.single_apply,he,Ne.symm he]

theorem supported (g : I → A) (L : Matrix (I × I) A ℂ) (i : I) :
    profile (record g) i * rows (L * cut (record g))ᴴ i = rows (L * cut (record g))ᴴ i := by
  rw [record_profile]
  ext e z
  by_cases he : e = i
  · subst e
    rw [Matrix.single_mul_apply_same,one_mul]
  rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ he]
  simp [rows,Matrix.mul_apply,cut,record,Matrix.single_apply,he]

theorem rank_record {g : I → A} (hg : Function.Surjective g) :
    (cut (record g)).rank = Fintype.card A := by
  choose t ht using hg
  let Q : Matrix (I × I) A ℂ := Matrix.of fun z a => if z = (t a,t a) then 1 else 0
  have right : cut (record g) * Q = 1 := by
    ext a b
    simp [Q,Matrix.mul_apply,mul_ite,cut,record,Matrix.single_apply,ht,Matrix.one_apply,eq_comm]
  apply le_antisymm (cut (record g)).rank_le_card_height
  have hh := Matrix.rank_mul_le_left (cut (record g)) Q
  rwa [right,Matrix.rank_one] at hh

theorem realizes {F : J → I → Bool} {U : Finset J} (hu : DistinctOn F U)
    {g : I → A} (hg : Function.Surjective g) :
    IsLeast (Set.range (loss (record g) F U)) ((Fintype.card I:ℝ) - Fintype.card A) := by
  simpa only [rank_record hg] using saturates (encodes_record g) hu (supported g)
end QGCT.Resilience
