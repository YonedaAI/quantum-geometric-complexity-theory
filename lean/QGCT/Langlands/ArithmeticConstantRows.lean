module

public import QGCT.Langlands.ArithmeticWires

/-!
# Constant tensor rows recover the individual predicate signs

In the induced Frobenius matrix, the nonzero diagonal entries are
exactly the rows constant on the coset space. The entry at a constant
row is the sign at that input. These facts are independent of the
coset section, including when the index is even.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open FiniteField PowerSeries Finset QGCT.GeometricComplexity

namespace QGCT.Langlands.Arithmetic

open Matrix

variable {G W : Type*} [Group G] {F : G} {D : Subgroup G} [Fintype (G ⧸ D)]

/-- Invariance under the cyclic generator forces a constant tensor row. -/
theorem constant_of_generator (hF : ∀ x, x ∈ Subgroup.zpowers F) (x : (G ⧸ D) → W)
    (hx : ∀ i, x i = x (F⁻¹ • i)) : ∃ w : W, x = fun _ => w := by
  let q : Cycles (inputSlots (G ⧸ D) F) := Quotient.mk _ (QuotientGroup.mk (1 : G))
  have hb : Function.Bijective (slot q) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨slot_injective q, ?_⟩
    rw [Fintype.card_fin, cycleLength_generator hF, Subgroup.index_eq_card, Fintype.card_eq_nat_card]
  have hc (n : ℕ) : x ((inputSlots (G ⧸ D) F)^[n] q.out) = x q.out := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', inputSlots_apply, ← hx, ih]
  refine ⟨x q.out, funext fun i => ?_⟩
  obtain ⟨j,rfl⟩ := hb.2 i
  exact hc j.val

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    [Fintype W] [DecidableEq W] (h : 2 ∣ Nat.card H)

private theorem exists_return_power (a : H) : ∃ n : ℕ, returnFrob k p m H ^ n = a := by
  classical
  obtain ⟨n,_,hn⟩ := mem_image.mp
    (mem_zpowers_iff_mem_range_orderOf.mp (returnFrob_generates k p m a))
  exact ⟨n,hn⟩

theorem probeParameter_power (f : W → Bool) (n : ℕ) :
    (probeParameter h f (returnFrob k p m H ^ n)).val =
      diagonal (fun x => phaseSign (f x) ^ n) := by
  rw [map_pow, probeParameter_return, Units.val_pow_eq_pow_val, phaseUnit_val,
    Phase.matrix, diagonal_pow]
  rfl

theorem probeParameter_offDiagonal (f : W → Bool) (a : H) {x y : W} (hxy : x ≠ y) :
    (probeParameter h f a).val x y = 0 := by
  obtain ⟨n,rfl⟩ := exists_return_power a
  rw [probeParameter_power, diagonal_apply_ne _ hxy]

theorem probeParameter_scalar (f : W → Bool) (a : H) (w : W) :
    (probeParameter h f a).val w w =
      (probeParameter h (fun _ : Unit => f w) a).val () () := by
  obtain ⟨n,rfl⟩ := exists_return_power a
  rw [probeParameter_power, probeParameter_power, diagonal_apply_eq, diagonal_apply_eq]

variable [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (s : CosetSection H)

/-- Evaluate the induced matrix on a constant row by applying the cyclic
character formula to the one-dimensional summand at that row. -/
theorem induced_constant_diagonal (f : W → Bool) (w : W) :
    (s.induce (probeParameter h f) (frob k p m)).val (fun _ => w) (fun _ => w) =
      phaseSign (f w) := by
  let g : Unit → Bool := fun _ => f w
  have hc := induce_trace_generator (frob_generates k p m) s (probeParameter h g)
  change _ = (probeParameter h g (returnFrob k p m H)).val.trace at hc
  rw [probeParameter_return, phaseUnit_val, Phase.matrix, trace_diagonal, trace,
    Fintype.sum_unique, Fintype.sum_unique] at hc
  change (s.induce (probeParameter h g) (frob k p m)).val default default = phaseSign (f w) at hc
  rw [← hc, CosetSection.induce_entry, CosetSection.induce_entry]
  exact prod_congr rfl fun i _ => probeParameter_scalar h f _ w

theorem induced_diagonal_ne_zero_iff (f : W → Bool)
    (x : (Gal(Extension k p m / k) ⧸ H) → W) :
    (s.induce (probeParameter h f) (frob k p m)).val x x ≠ 0 ↔
      ∃ w : W, x = fun _ => w := by
  constructor
  · intro hx
    rw [CosetSection.induce_entry] at hx
    apply constant_of_generator (frob_generates k p m)
    intro i
    by_contra hne
    exact hx (prod_eq_zero (mem_univ i) (probeParameter_offDiagonal h f _ hne))
  · rintro ⟨w,rfl⟩
    rw [induced_constant_diagonal]
    cases f w <;> simp [phaseSign]

end QGCT.Langlands.Arithmetic
