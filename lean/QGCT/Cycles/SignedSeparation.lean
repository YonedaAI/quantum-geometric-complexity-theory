module

public import QGCT.Cycles.SignedArithmetic
public import QGCT.Cycles.Threshold

/-!
# A linear rank presentation with exponential minimum Frobenius row count

The predicate is the ordinary threshold that all but one mark be
visible. The unrestricted binary pool and the simultaneous conjugacy
models use the same marks.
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

open Marking

/-- A normalized pool and a baseline independent of the coefficient field. -/
def Uniform (M : Set α → Prop) (r b : ℕ) :=
  ∃ E : Form α (Fin r), ∀ (K : Type) [Field K], Realizes K E.pool b M

omit [Fintype α] [DecidableEq α] in
theorem Uniform.of_pool {J : Type*} [Fintype I] [DecidableEq I]
    {M : Set α → Prop} {r b : ℕ} {P : BinaryPool α I J}
    (hr : Fintype.card I=r) (hp : ∀ (K : Type) [Field K], Realizes K P b M) :
    Uniform M r b := by
  let e := (Fintype.equivFinOfCardEq hr).symm
  have hh (K : Type) [Field K] : Realizes K (P.reindex e) b M := by
    intro S
    rw [show ranks K (P.reindex e) S=ranks K P S from Set.ext (fun _ => Contract.reindex_iff e)]
    exact hp K S
  obtain ⟨E,he⟩ := normalized (hh ℚ Set.univ).1
  refine ⟨E,fun K _ S => ?_⟩
  rw [same_ranks (he S)]
  exact hh K S

omit [DecidableEq α] in
theorem uniform_threshold {d : ℕ} (hd : 0<d) :
    Uniform (threshold α d) (Coverage.size (Fintype.card α) d)
      (Coverage.price (Fintype.card α) d) := by
  obtain ⟨P,hr,hp⟩ := Coverage.threshold α hd
  apply Uniform.of_pool (P:=P) hr
  intro K _ S
  by_cases hs : d≤S.ncard <;>
    simpa only [Set.fintypeCard_eq_ncard,threshold,hs,↓reduceIte] using (hp K).2 S

omit [DecidableEq α] in
theorem uniform_face_threshold (hm : 2≤Fintype.card α) :
    Uniform (threshold α (Fintype.card α-1)) (28*Fintype.card α+14)
      (28*Fintype.card α+7) := by
  have h := uniform_threshold (α:=α) (d:=Fintype.card α-1) (by omega)
  rw [Coverage.size,Coverage.price,show Fintype.card α+1-(Fintype.card α-1)=2 by omega] at h
  convert h using 1 <;> ring


open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable
    {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

theorem threshold_separation (hm : 2≤Fintype.card α) :
    ∃ M : Set α → Prop,
      Uniform M (28*Fintype.card α+14) (28*Fintype.card α+7) ∧
      ∀ n, FrobPresents h s M n ↔
        Fintype.card α * (Fintype.card α-1).choose (Fintype.card α/2) ≤ 2*n :=
  ⟨_,uniform_face_threshold hm,fun _ => frob_threshold h s hm⟩


omit [DecidableEq α] in
theorem threshold_exponential (hm : 2≤Fintype.card α) {n : ℕ}
    (hp : FrobPresents h s (threshold α (Fintype.card α-1)) n) :
    2^(Fintype.card α-2) ≤ n := by
  obtain ⟨f,g,he⟩ := (frob_iff h s).mp hp
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0<Fintype.card α)
  let T := (univ : Finset α).erase i
  have ht : T.card=Fintype.card α-1 := by simp [T]
  have hT : differs (tables f g) T := by
    rw [he,threshold,Set.ncard_coe_finset,ht]
  have hh : ∀ U : Finset α, U ⊂ T → ¬ differs (tables f g) U := by
    intro U hu
    rw [he,threshold,Set.ncard_coe_finset,←ht]
    exact Nat.not_le.mpr (card_lt_card hu)
  have hl := minimal_bound f g hT hh
  rw [Fintype.card_fin,ht,Nat.sub_sub] at hl
  exact hl

end Signed

end Switching

end QGCT.Cycles
