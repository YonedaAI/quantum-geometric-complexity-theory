module

public import QGCT.Langlands.ArithmeticCharacter
public import QGCT.Langlands.ArithmeticCycles
public import QGCT.Langlands.ArithmeticVerifier

/-!
# Tensor induction and affine L-series

Take a finite constant-field extension, a subgroup of index `r`, and a
representation of that subgroup. The complete local and global data
after tensor induction are determined by a finite list of powered
traces at the first return of Frobenius. For a sign diagonal at the
return, the first coefficient already recovers its acceptance count.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix FiniteField PowerSeries

namespace QGCT.Langlands.Arithmetic

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (m : ℕ) [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}

/-- The subgroup generator obtained from the first Frobenius return. -/
def returnFrob (D : Subgroup (Gal(Extension k p m / k))) : D :=
  returnGenerator D (frob_generates k p m)

theorem returnFrob_generates (x : H) : x ∈ Subgroup.zpowers (returnFrob k p m H) :=
  returnGenerator_generates H (frob_generates k p m) x

theorem returnFrob_order (D : Subgroup (Gal(Extension k p m / k))) :
    orderOf (returnFrob k p m D) = Nat.card D :=
  orderOf_eq_card_of_forall_mem_zpowers (returnFrob_generates k p m)

variable [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    {W : Type*} [Fintype W] [DecidableEq W]

theorem induce_local_trace (s : CosetSection H) (ρ : H →* GL W ℂ) (P : Place k) :
    (s.induce ρ (localFrob k p m P)).val.trace =
      ((ρ (returnFrob k p m H) ^ (degree P / Nat.gcd H.index (degree P))).val.trace) ^
        Nat.gcd H.index (degree P) := by
  rw [localFrob, induce_trace_power (frob_generates k p m), map_pow]
  rfl

/-- Only the character of the first return is needed for the linear term. -/
theorem coeff_one_induce (s : CosetSection H) (ρ : H →* GL W ℂ) :
    coeff 1 (affineL (Nat.card k) (s.induce ρ (frob k p m)).val) =
      (Nat.card k : ℂ) * (ρ (returnFrob k p m H)).val.trace := by
  rw [coeff_one_affineL, induce_trace_generator (frob_generates k p m)]
  rfl

/-- Exact criterion for equality of the global L-series of two tensor
inductions. The two sections may be chosen independently. -/
theorem affineL_induce_eq_iff (s t : CosetSection H) (ρ σ : H →* GL W ℂ) :
    affineL (Nat.card k) (s.induce ρ (frob k p m)).val =
      affineL (Nat.card k) (t.induce σ (frob k p m)).val ↔
    ∀ j < m,
      ((ρ (returnFrob k p m H) ^ (j / Nat.gcd H.index j)).val.trace) ^ Nat.gcd H.index j =
      ((σ (returnFrob k p m H) ^ (j / Nat.gcd H.index j)).val.trace) ^ Nat.gcd H.index j := by
  rw [affineL_eq_iff_frob_traces]
  simp_rw [induce_trace_power (frob_generates k p m)]
  simp only [map_pow, returnFrob]

theorem affineL_induce_independent (s t : CosetSection H) (ρ : H →* GL W ℂ) :
    affineL (Nat.card k) (s.induce ρ (frob k p m)).val =
      affineL (Nat.card k) (t.induce ρ (frob k p m)).val :=
  (affineL_induce_eq_iff k p m s t ρ ρ).mpr fun _ _ => rfl

theorem coeff_one_induce_born [Nonempty W] (s : CosetSection H) (ρ : H →* GL W ℂ)
    {f : W → Bool} (hf : ρ (returnFrob k p m H) = phaseUnit f) :
    coeff 1 (affineL (Nat.card k) (s.induce ρ (frob k p m)).val) =
      (Nat.card k : ℂ) * ((Fintype.card W : ℂ) * (1 - 2 * (Phase.born f : ℂ))) := by
  rw [coeff_one_induce, hf, phaseUnit_val, Phase.trace_born]

/-- Tensor induction on this sign family preserves and reflects the
acceptance count. -/
theorem affineL_induce_eq_iff_count (s t : CosetSection H) (ρ σ : H →* GL W ℂ)
    {f g : W → Bool} (hf : ρ (returnFrob k p m H) = phaseUnit f)
    (hg : σ (returnFrob k p m H) = phaseUnit g) :
    affineL (Nat.card k) (s.induce ρ (frob k p m)).val =
      affineL (Nat.card k) (t.induce σ (frob k p m)).val ↔
    Phase.count f = Phase.count g := by
  constructor
  · intro h
    have he := congrArg (coeff 1) h
    rw [coeff_one_induce, coeff_one_induce, hf, hg, phaseUnit_val, phaseUnit_val,
      Phase.trace_eq, Phase.trace_eq] at he
    have ht := mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card k : ℂ) ≠ 0) he
    exact Nat.cast_injective (R := ℂ)
      (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (sub_right_inj.mp ht))
  · intro h
    have hc : IsConj (phaseUnit f) (phaseUnit g) := by
      rw [← affineL_eq_iff_isConj (q := Nat.card k) Nat.card_pos.ne' (m := 2) (by decide)
        (phaseUnit_sq f) (phaseUnit_sq g), phaseUnit_val, phaseUnit_val,
        phase_affineL_eq_iff_count Nat.card_pos.ne']
      exact h
    obtain ⟨U,hU⟩ := isConj_iff.mp hc
    rw [affineL_induce_eq_iff]
    intro j _
    rw [hf, hg, ← hU, ← MulAut.conj_apply, ← map_pow, MulAut.conj_apply, Units.val_mul,
      Units.val_mul, Matrix.trace_units_conj]

end QGCT.Langlands.Arithmetic
