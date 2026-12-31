module

public import QGCT.Langlands.CosetInduction
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Tensor induction for cyclic groups

Let `F` generate a group and let `H` have finite index `r`. On the
cosets the power `F^d` acts in `gcd(r,d)` cycles, each of length
`r/gcd(r,d)`. All return elements are equal in `H`. Consequently
the character of tensor induction at any power of the generator is a
power of a single subgroup character.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset Function

namespace QGCT.Langlands.Arithmetic

variable {G : Type*} [Group G] (H : Subgroup G) {F : G}
    (hF : ∀ x, x ∈ Subgroup.zpowers F)

private theorem cyclic_of_generator {f : G} (hf : ∀ x, x ∈ Subgroup.zpowers f) :
    IsCyclic G :=
  ⟨f, fun x => Subgroup.mem_zpowers_iff.mp (hf x)⟩

/-- The first return of the generator belongs to the subgroup. -/
def returnGenerator (h : ∀ x, x ∈ Subgroup.zpowers F) : H :=
  ⟨F ^ H.index, by
    let := cyclic_of_generator h
    let : CommGroup G := IsCyclic.commGroup
    exact H.pow_index_mem F⟩

@[simp] theorem returnGenerator_val (h : ∀ x, x ∈ Subgroup.zpowers F) :
    (returnGenerator H h : G) = F ^ H.index := rfl

include hF

private theorem order_projected [H.Normal] :
    orderOf (QuotientGroup.mk' H F) = H.index := by
  let π := QuotientGroup.mk' H
  change orderOf (π F) = H.index
  rw [Subgroup.index_eq_card]
  refine orderOf_eq_card_of_forall_mem_zpowers fun x => ?_
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective H x
  obtain ⟨b,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hF a)
  change π (F ^ b) ∈ _
  rw [map_zpow]
  exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) b

/-- Every element of the subgroup is a power of the first return. -/
theorem returnGenerator_generates (x : H) :
    x ∈ Subgroup.zpowers (returnGenerator H hF) := by
  let := cyclic_of_generator hF
  let : CommGroup G := IsCyclic.commGroup
  obtain ⟨a,ha⟩ := Subgroup.mem_zpowers_iff.mp (hF x.val)
  have hd : (H.index : ℤ) ∣ a := by
    rw [← order_projected H hF, orderOf_dvd_iff_zpow_eq_one, ← map_zpow, ha,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact x.property
  obtain ⟨b,rfl⟩ := hd
  refine Subgroup.mem_zpowers_iff.mpr ⟨b, Subtype.ext ?_⟩
  rw [Subgroup.coe_zpow, returnGenerator_val, ← ha, _root_.zpow_mul, zpow_natCast]

variable [Fintype (G ⧸ H)]

theorem cycleLength_power (d : ℕ) (q : Cycles (inputSlots (G ⧸ H) (F ^ d))) :
    cycleLength q = H.index / Nat.gcd H.index d := by
  let := cyclic_of_generator hF
  let : CommGroup G := IsCyclic.commGroup
  let π := QuotientGroup.mk' H
  have hf : orderOf (π F) = H.index := order_projected H hF
  have hp : orderOf (π ((F ^ d)⁻¹)) = H.index / Nat.gcd H.index d := by
    rw [map_inv, orderOf_inv, map_pow, orderOf_pow, hf]
  rw [← hp, cycleLength, ← Nat.dvd_right_iff_eq]
  intro n
  rw [← isPeriodicPt_iff_minimalPeriod_dvd, orderOf_dvd_iff_pow_eq_one, IsPeriodicPt, IsFixedPt,
    ← Equiv.Perm.coe_pow, ← inputSlots_pow, inputSlots_apply, ← map_pow, inv_pow]
  have hs (g : G) (x : G ⧸ H) : g • x = π g * x := by
    refine QuotientGroup.induction_on x fun a => ?_
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.mk_mul]
    rfl
  rw [hs, mul_eq_right]

open scoped Classical in
theorem card_cycles_power (d : ℕ) :
    Fintype.card (Cycles (inputSlots (G ⧸ H) (F ^ d))) = Nat.gcd H.index d := by
  have hi : 0 < H.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
  have he := Fintype.card_congr (cycleSlots (inputSlots (G ⧸ H) (F ^ d)))
  rw [Fintype.card_sigma] at he
  simp only [Fintype.card_fin, cycleLength_power H hF, sum_const, card_univ, smul_eq_mul] at he
  rw [Fintype.card_eq_nat_card (α := G ⧸ H), ← Subgroup.index_eq_card] at he
  apply Nat.eq_of_mul_eq_mul_right (Nat.div_pos (Nat.le_of_dvd hi (Nat.gcd_dvd_left _ d))
    (Nat.gcd_pos_of_pos_left d hi))
  rw [he, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

variable {H}

theorem transition_power (s : CosetSection H) (d : ℕ)
    (q : Cycles (inputSlots (G ⧸ H) (F ^ d))) :
    s.transition ((F ^ d) ^ cycleLength q) q.out =
      returnGenerator H hF ^ (d / Nat.gcd H.index d) := by
  let := cyclic_of_generator hF
  let : CommGroup G := IsCyclic.commGroup
  apply Subtype.ext
  rw [s.transition_return, mul_comm ((F ^ d) ^ cycleLength q), inv_mul_cancel_left,
    Subgroup.coe_pow, returnGenerator_val, ← pow_mul, ← pow_mul, cycleLength_power H hF,
    ← Nat.mul_div_assoc d (Nat.gcd_dvd_left _ _),
    ← Nat.mul_div_assoc H.index (Nat.gcd_dvd_right _ _), Nat.mul_comm d]

variable {W R : Type*} [Fintype W] [DecidableEq W] [CommSemiring R]
    [DecidableEq (G ⧸ H)]

/-- Closed formula for the induced trace at a power of a cyclic generator. -/
theorem induce_trace_power (s : CosetSection H) (ρ : H →* GL W R) (d : ℕ) :
    (s.induce ρ (F ^ d)).val.trace =
      (ρ (returnGenerator H hF ^ (d / Nat.gcd H.index d))).val.trace ^ Nat.gcd H.index d := by
  classical
  rw [s.induce_character]
  simp_rw [transition_power hF]
  rw [prod_const, card_univ, card_cycles_power H hF]

theorem induce_trace_generator (s : CosetSection H) (ρ : H →* GL W R) :
    (s.induce ρ F).val.trace = (ρ (returnGenerator H hF)).val.trace := by
  simpa using induce_trace_power hF s ρ 1

end QGCT.Langlands.Arithmetic
