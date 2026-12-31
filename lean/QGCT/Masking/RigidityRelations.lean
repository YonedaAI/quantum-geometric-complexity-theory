module

public import QGCT.Masking.RigidityWeights

/-!
# An obstruction to prescribing signs

A finite family of signs changes multiplicatively under a common
permutation action. If all positive signs force the flag positive,
a product of signs must equal the flag everywhere. Any smallest such
product is independent. Its span contains no other sign of the family
apart from possible duplicates of the factors.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Rigidity

structure SignSystem (I D : Type*) where
  Y : I → D → ℤ
  flag : D → ℤ
  act : D → Equiv.Perm D
  origin : D
  sign_sq : ∀ i x, Y i x ^ 2 = 1
  flag_sq : ∀ x, flag x ^ 2 = 1
  sign_act : ∀ i a x, Y i (act a x) = Y i a * Y i x
  flag_act : ∀ a x, flag (act a x) = flag a * flag x
  sign_origin : ∀ i, Y i origin = 1
  flag_origin : flag origin = 1

namespace SignSystem

variable {D I : Type*} (M : SignSystem I D)

def Relation (S : Finset I) : Prop := ∀ x, block M.Y S x = M.flag x

def Realizes (A : Finset I) : Prop := ∃ x, M.flag x = -1 ∧ ∀ i ∈ A, M.Y i x = 1

theorem block_act (S : Finset I) (a x : D) :
    block M.Y S (M.act a x) = block M.Y S a * block M.Y S x := by
  simp only [block,M.sign_act,prod_mul_distrib]

variable [Fintype D]

theorem trivial_of_sum (F : D → ℤ) (hm : ∀ a x, F (M.act a x) = F a * F x)
    (hs : ∑ x, F x ≠ 0) (a : D) : F a = 1 := by
  have he : ∑ x, F x = F a * ∑ x, F x := by
    rw [mul_sum]
    exact (Fintype.sum_equiv (M.act a) _ _ fun x => (hm a x).symm).symm
  exact mul_right_cancel₀ hs (he.symm.trans (one_mul _).symm)

theorem exists_relation (A : Finset I) (hn : ¬ M.Realizes A) :
    ∃ S ⊆ A, M.Relation S := by
  have hp (x : D) : 0 ≤ M.flag x * weight M.Y A (fun _ => 1) x := by
    rcases weight_value M.Y A (fun _ => 1) M.sign_sq (fun _ => by decide) x with h|h
    · simp [h]
    rw [h]
    rcases sq_eq_one_iff.mp (M.flag_sq x) with hx|hx
    · rw [hx]; positivity
    exfalso
    apply hn
    refine ⟨x,hx,fun i hi => ?_⟩
    apply (sq_eq_one_iff.mp (M.sign_sq i x)).resolve_right
    intro he
    have hz : weight M.Y A (fun _ => 1) x = 0 := by
      apply prod_eq_zero hi
      rw [he]
      norm_num
    exact (by positivity : (0 : ℤ) < 2^A.card).ne (hz.symm.trans h)
  have hs : 0 < ∑ x, M.flag x * weight M.Y A (fun _ => 1) x := by
    apply sum_pos' (fun x _ => hp x)
    refine ⟨M.origin,mem_univ _,?_⟩
    simp only [weight,M.flag_origin,M.sign_origin,one_mul,prod_const]
    positivity
  rw [expand_weight] at hs
  obtain ⟨S,hS,hc⟩ := exists_ne_zero_of_sum_ne_zero hs.ne'
  refine ⟨S,mem_powerset.mp hS,fun x => ?_⟩
  have he : M.flag x * block M.Y S x = 1 := by
    apply M.trivial_of_sum (fun y => M.flag y * block M.Y S y) _ (right_ne_zero_of_mul hc)
    intro a y
    rw [M.flag_act,M.block_act]
    ring
  calc
    _ = M.flag x * (M.flag x * block M.Y S x) := by
      rw [← mul_assoc,← sq,M.flag_sq,one_mul]
    _ = _ := by rw [he,mul_one]

def Minimal (A S : Finset I) : Prop :=
  S ⊆ A ∧ M.Relation S ∧ ∀ T ⊆ A, M.Relation T → S.card ≤ T.card

theorem exists_minimal (A : Finset I) (hn : ¬ M.Realizes A) :
    ∃ S, M.Minimal A S := by
  classical
  obtain ⟨T,hT,ht⟩ := M.exists_relation A hn
  have h : (A.powerset.filter M.Relation).Nonempty :=
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr hT,ht⟩⟩
  obtain ⟨S,hS,hs⟩ := exists_min_image _ card h
  exact ⟨S,mem_powerset.mp (mem_filter.mp hS).1,(mem_filter.mp hS).2,
    fun U hu hU => hs U (mem_filter.mpr ⟨mem_powerset.mpr hu,hU⟩)⟩

variable {M} {A S : Finset I}

theorem Minimal.independent (h : M.Minimal A S) (T : Finset I) (ht : T ⊆ S)
    (hne : T.Nonempty) : ∑ x, block M.Y T x = 0 := by
  classical
  by_contra hn
  have he := M.trivial_of_sum _ (M.block_act T) hn
  have hs : M.Relation (S \ T) := by
    intro x
    rw [← h.2.1 x]
    have hp : block M.Y (S \ T) x * block M.Y T x = block M.Y S x := prod_sdiff ht
    rwa [he,mul_one] at hp
  have hh := h.2.2 _ (sdiff_subset.trans h.1) hs
  rw [card_sdiff_of_subset ht] at hh
  have := card_pos.mpr hne
  have := card_le_card ht
  omega

omit [Fintype D] in
theorem Minimal.isolated (h : M.Minimal A S) (T : Finset I) (ht : T ⊆ S)
    (i : I) (hi : i ∈ A) (he : ∀ x, block M.Y T x = M.Y i x) : T.card ≤ 1 := by
  classical
  have hprod (x : D) : block M.Y (S \ T) x * M.Y i x = M.flag x := by
    rw [← he,← h.2.1]
    exact prod_sdiff ht
  have hsub : S \ T ⊆ A := sdiff_subset.trans h.1
  suffices ∃ U ⊆ A, M.Relation U ∧ U.card ≤ (S \ T).card + 1 by
    obtain ⟨U,hU,hu,hsize⟩ := this
    have := h.2.2 _ hU hu
    rw [card_sdiff_of_subset ht] at hsize
    have := card_le_card ht
    omega
  by_cases hn : i ∈ S \ T
  · refine ⟨(S \ T).erase i,(erase_subset _ _).trans hsub,?_,
      (card_erase_le).trans (Nat.le_succ _)⟩
    intro x
    rw [← hprod]
    unfold block
    rw [← prod_erase_mul _ _ hn,mul_assoc, ← sq,M.sign_sq,mul_one]
  refine ⟨insert i (S \ T),insert_subset hi hsub,?_,card_insert_le _ _⟩
  intro x
  rw [← hprod,block,prod_insert hn,mul_comm]
  rfl

end SignSystem

end Rigidity

end QGCT.Masking
