module

public import QGCT.Torsion.Normal

/-!
# Exactly seventy-two elements or an infinite-order word
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Torsion

theorem hU : U ∈ group U zero := Subgroup.subset_closure (by simp)

theorem hX : zero ∈ group U zero := Subgroup.subset_closure (by simp)

theorem advance {A : GL₂} {i j : ℕ} {b : Bool} (h : A.val = shape i j b) (k : ℕ) :
    (U ^ k * A).val = shape i (j+k) b := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ',mul_assoc,Units.val_mul,ih,tick_shape,Nat.add_assoc]

theorem make (i j : ℕ) (b : Bool) :
    ∃ A : group U zero, A.val.val = shape i j b := by
  have he : (1 : GL₂).val = shape 0 0 false := by simp [shape,one_fin_two]
  obtain ⟨A,hA⟩ : ∃ A : group U zero, A.val.val = shape 0 0 (!b) := by
    cases b
    · exact ⟨⟨zero,hX⟩,by simp [swap,shape]⟩
    exact ⟨1,he⟩
  have hk (n : ℕ) := (group U zero).pow_mem hU n
  let B := zero * (U^i * A.val)
  have hb : B ∈ group U zero := (group U zero).mul_mem hX ((group U zero).mul_mem (hk i) A.property)
  have hh : B.val = shape i 0 b := by
    unfold B
    rw [Units.val_mul,advance hA,swap_shape,zero_add,Bool.not_not]
  exact ⟨⟨U^j * B,(group U zero).mul_mem (hk j) hb⟩,by simpa using advance hh j⟩

theorem equivalence : Nonempty (Code ≃ group U zero) := by
  have h (c : Code) : ∃ A : group U zero, A.val.val = decode c := make _ _ _
  choose g hg using h
  have hi : Function.Injective g := by
    intro x y he
    exact unique (by rw [← hg,he,hg])
  have hs : Function.Surjective g := by
    intro A
    obtain ⟨c,hc⟩ := coded A
    exact ⟨c,Subtype.ext (Units.ext ((hg c).trans hc.symm))⟩
  exact ⟨Equiv.ofBijective g ⟨hi,hs⟩⟩

theorem small : Finite (group U zero) ∧ Nat.card (group U zero) = 72 := by
  obtain ⟨e⟩ := equivalence
  refine ⟨Finite.of_equiv _ e,?_⟩
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card]
  simp [Code]

variable {t : ℝ} (ht : |t| < 1)

theorem finite_iff : Finite (group U (R ht)) ↔ t = 0 := by
  refine ⟨finite_zero ht,?_⟩
  rintro rfl
  exact small.1

theorem size_iff : Nat.card (group U (R ht)) = 72 ↔ t = 0 := by
  constructor
  · intro hn
    have : Finite (group U (R ht)) := Nat.finite_of_card_ne_zero (by omega)
    exact finite_zero ht this
  rintro rfl
  exact small.2

include ht in
theorem words_iff :
    Returns (tick * reflect t) ∧ Returns (tick ^ 3 * reflect t) ↔ t = 0 := by
  refine ⟨fun h => short_words ht h.1 h.2,fun he => ?_⟩
  have hf := (finite_iff ht).mpr he
  constructor
  · have hh := moves hf 1
    rw [pow_one] at hh
    exact hh
  exact moves hf 3

end QGCT.Torsion
