module

public import QGCT.Holography.Character

/-!
# Isometric encodings and the exact logical and erased contributions to cut price
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Holography

open Matrix
open scoped ComplexConjugate
variable {I A E : Type*} [Fintype I] [DecidableEq I] [Fintype A]
variable {V : E → Matrix A I ℂ} {X Y : Matrix I I ℂ}

open TensorPricing
variable [Fintype E]

def Encodes (V : E → Matrix A I ℂ) := ∑ e, (V e)ᴴ * V e = 1

omit [Fintype I] in
theorem Encodes.profile_trace (h : Encodes V) (i : I) :
    (profile V i).trace = 1 := by
  have he := congrArg (fun M : Matrix I I ℂ => M i i) (show ∑ e, (V e)ᴴ * V e = 1 from h)
  simpa only [Matrix.trace,Matrix.diag_apply,profile,Matrix.of_apply,Matrix.sum_apply,
    one_apply_eq] using he

omit [Fintype I] in
theorem Encodes.profile_pos (h : Encodes V) (i : I) : 0 < (profile V i).rank := by
  apply Triangle.rank_pos_of_ne_zero
  intro hz
  have he := h.profile_trace i
  rw [hz,trace_zero] at he
  exact zero_ne_one he

theorem Encodes.size (h : Encodes V) (hl : Labels V) :
    Fintype.card I ≤ (cut V).rank := by
  rw [hl.area]
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using
    (sum_le_sum (s:=univ) (f:=fun _ => 1) (g:=fun i => (profile V i).rank)
      (fun i _ => h.profile_pos i))

theorem Encodes.dimension (h : Encodes V) (hl : Labels V) :
    Fintype.card I ≤ Fintype.card A := (h.size hl).trans (rank_le_card_height _)

theorem Encodes.split_price {P : Type*} [PseudoMetricSpace P] (h : Encodes V)
    (hl : Labels V) (hx : Recovers V X) (hne : ∀ i j, X i j ≠ 0) (i : I) (x y : P) :
    IsLeast (networkPrices x y (cut V))
      (dist x y * (bits (Fintype.card I) + bits (profile V i).rank)) := by
  have : Nonempty I := ⟨i⟩
  rw [←bits_mul Fintype.card_pos (h.profile_pos i)]
  exact hl.coherent_price hx hne i x y

def plain (I : Type*) [DecidableEq I] : Unit → Matrix I I ℂ := fun _ => 1

theorem plain_encoding : Encodes (plain I) := by simp [Encodes,plain]

theorem plain_recovers (M : Matrix I I ℂ) : Recovers (plain I) M :=
  ⟨M,fun _ => by simp [plain]⟩

theorem plain_area : (cut (plain I)).rank = Fintype.card I :=
  le_antisymm (Matrix.rank_le_card_height _)
    (plain_encoding.size (fun _ => plain_recovers _))
end QGCT.Holography
