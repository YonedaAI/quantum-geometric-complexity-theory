module

public import QGCT.Langlands.ArithmeticParseval
public import Mathlib.Data.Fintype.Powerset

/-!
# What is lost by omitting one parity twist?

For a fixed omitted twist the only collision between distinct truth
tables is the corresponding parity and its complement. In particular,
every parity twist is necessary for universal identification in this
family, even when one compares the entire Euler products.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open FiniteField PowerSeries Finset QGCT.GeometricComplexity

namespace QGCT.Langlands.Arithmetic

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Encode a subset of the input coordinates as its indicator bit string. -/
def subsetBits : Finset L ≃ (L → Bool) where
  toFun S i := decide (i ∈ S)
  invFun x := univ.filter fun i => x i = true
  left_inv S := by ext; simp
  right_inv x := by funext i; simp

theorem walsh_support (S T : Finset L) :
    walsh (subsetBits S) T = (-1 : ℂ) ^ (T ∩ S).card := by
  simp only [walsh, subsetBits, Equiv.coe_fn_mk, phaseSign, decide_eq_true_eq,
    ← prod_filter, filter_mem_eq_inter, prod_const]

theorem walsh_subsetBits (S T : Finset L) :
    walsh (subsetBits S) T = walsh (subsetBits T) S := by
  rw [walsh_support, walsh_support, inter_comm]

/-- Orthogonality when summing over all inputs. -/
theorem walsh_dual (S T : Finset L) :
    ∑ x : L → Bool, walsh x S * walsh x T =
      if S = T then (2 : ℂ) ^ Fintype.card L else 0 := by
  have hu := walsh_orthogonality (subsetBits S) (subsetBits T) univ
  rw [powerset_univ, card_univ] at hu
  simp only [mem_univ, forall_const, ← funext_iff, subsetBits.injective.eq_iff] at hu
  rw [← hu]
  refine Fintype.sum_equiv subsetBits.symm _ _ ?_
  intro x
  obtain ⟨U, rfl⟩ := subsetBits.surjective x
  rw [Equiv.symm_apply_apply, walsh_support, walsh_support, walsh_support, walsh_support,
    inter_comm S, inter_comm T]

/-- The parity of a subset of coordinates, with a constant bit added. -/
def signedParity (S : Finset L) (b : Bool) (x : L → Bool) := b ^^ parityProbe id S x

omit [Fintype L] [DecidableEq L] in
theorem phaseSign_signedParity (S : Finset L) (b : Bool) (x : L → Bool) :
    phaseSign (signedParity S b x) = phaseSign b * walsh x S := by
  rw [signedParity, phaseSign_xor, phaseSign_parityProbe, id_eq]

theorem inputMoment_signedParity (S T : Finset L) (b : Bool) :
    inputMoment (signedParity S b) T =
      phaseSign b * (if S = T then (2 : ℂ) ^ Fintype.card L else 0) := by
  simp only [inputMoment, phaseSign_signedParity, _root_.mul_assoc, ← mul_sum, walsh_dual]

omit [Fintype L] [DecidableEq L] in
theorem signedParity_ne (S : Finset L) (b : Bool) :
    signedParity S b ≠ signedParity S (!b) := by
  intro he
  have hh := congrFun he (fun _ => false)
  unfold signedParity at hh
  cases b <;> simp at hh

private theorem phaseSign_injective : Function.Injective phaseSign := by
  intro a b
  cases a <;> cases b <;> norm_num [phaseSign]

private theorem phaseSign_pair (a b u v : Bool) (hne : u ≠ v)
    (he : phaseSign a - phaseSign b = phaseSign u - phaseSign v) : a = u ∧ b = v := by
  cases a <;> cases b <;> cases u <;> cases v <;> norm_num [phaseSign] at *

private theorem missed_moment (f g : (L → Bool) → Bool) (S : Finset L)
    (hh : ∀ T, T ≠ S → inputMoment f T = inputMoment g T) (x : L → Bool) :
    (2 : ℂ) ^ Fintype.card L * (phaseSign (f x) - phaseSign (g x)) =
      (inputMoment f S - inputMoment g S) * walsh x S := by
  rw [mul_sub, ← inputMoment_inversion, ← inputMoment_inversion, ← sum_sub_distrib,
    Finset.sum_eq_single S]
  · exact (sub_mul _ _ _).symm
  · intro T _ ht
    rw [hh T ht, sub_self]
  · simp

theorem missed_moment_iff (f g : (L → Bool) → Bool) (S : Finset L) :
    (∀ T, T ≠ S → inputMoment f T = inputMoment g T) ↔
      f = g ∨ ∃ b, f = signedParity S b ∧ g = signedParity S (!b) := by
  constructor
  · intro hh
    let o : L → Bool := fun _ => false
    have ho := missed_moment f g S hh o
    have hwo : walsh o S = 1 := by simp [walsh, o, phaseSign]
    rw [hwo, mul_one] at ho
    have hx (x : L → Bool) : phaseSign (f x) - phaseSign (g x) =
        phaseSign (signedParity S (f o) x) - phaseSign (signedParity S (g o) x) := by
      apply mul_left_cancel₀ (pow_ne_zero (Fintype.card L) (by norm_num : (2 : ℂ) ≠ 0))
      rw [missed_moment f g S hh, phaseSign_signedParity, phaseSign_signedParity, ← sub_mul,
        ← _root_.mul_assoc, ho]
    by_cases hb : f o = g o
    · left
      funext x
      apply phaseSign_injective
      have h := hx x
      rwa [hb, sub_self, sub_eq_zero] at h
    · right
      have hg : g o = !(f o) := by cases hf : f o <;> cases hg : g o <;> simp_all
      have he (x : L → Bool) : f x = signedParity S (f o) x ∧ g x = signedParity S (g o) x := by
        apply phaseSign_pair _ _ _ _ _ (hx x)
        exact fun eq => hb (Bool.xor_left_inj.mp eq)
      exact ⟨f o, funext fun x => (he x).1, hg ▸ funext fun x => (he x).2⟩
  · rintro (rfl|⟨b,rfl,rfl⟩) T ht
    · rfl
    · simp [inputMoment_signedParity, Ne.symm ht]

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

/-- Exact residual ambiguity for one omitted arithmetic probe. -/
theorem inputL_omission_iff (f g : (L → Bool) → Bool) (S : Finset L) :
    (∀ T, T ≠ S → inputL h s f T = inputL h t g T) ↔
      f = g ∨ ∃ b, f = signedParity S b ∧ g = signedParity S (!b) := by
  simp only [inputL_eq_iff_moment, missed_moment_iff]

/-- A fixed family of parity twists identifies arbitrary predicates
if and only if it includes every subset. -/
theorem universal_inputL_iff (P : Finset L → Prop) :
    (∀ f g : (L → Bool) → Bool, (∀ S, P S → inputL h s f S = inputL h t g S) → f = g) ↔
      ∀ S, P S := by
  constructor
  · intro hh S
    by_contra hs
    have he := (inputL_omission_iff h s t _ _ S).mpr (Or.inr ⟨false,rfl,rfl⟩)
    exact signedParity_ne S false (hh _ _ fun T hT => he T (fun eq => hs (eq ▸ hT)))
  · intro hh f g he
    exact (inputAgreement_iff_eq_of_full h s t f g _ le_rfl).mp (fun S _ => he S (hh S))

theorem universal_inputAgreement_iff (L : Type*) [Fintype L] [DecidableEq L] (d : ℕ) :
    (∀ f g : (L → Bool) → Bool, InputAgreement h s t f g d → f = g) ↔
      Fintype.card L ≤ d := by
  rw [show (∀ f g : (L → Bool) → Bool, InputAgreement h s t f g d → f = g) ↔
      (∀ S : Finset L, S.card ≤ d) from universal_inputL_iff h s t (fun S : Finset L => S.card ≤ d)]
  exact ⟨fun hh => by simpa using hh univ, fun hd S => (card_le_univ S).trans hd⟩

end QGCT.Langlands.Arithmetic
