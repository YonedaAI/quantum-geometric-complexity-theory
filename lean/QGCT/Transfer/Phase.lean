module

public import QGCT.Quantum.Verifier
public import QGCT.Langlands.CosetInduction
public import QGCT.TensorPricing.Bond
public import Mathlib.Data.ZMod.Basic

/-!
# The phase representation of a verifier

One Boolean table determines a flagged quantum state, a group element, a
matrix orbit and a two-site tensor. All of their diagnostics below recover
the same integer. Tensor induction computes products of return characters,
not a new resource bound on the classical circuit that generated the table.
-/

@[expose] public section
noncomputable section

namespace QGCT.Phase

open Matrix Finset Quantum TensorPricing Langlands

variable {W : Type*}

abbrev GroupOf (W : Type*) := Multiplicative (W → ZMod 2)

def encode (f : W → Bool) : GroupOf W :=
  Multiplicative.ofAdd (fun i => if f i then 1 else 0)

def decode (g : GroupOf W) (i : W) : Bool := decide (g.toAdd i ≠ 0)

@[simp] theorem decode_encode (f : W → Bool) : decode (encode f) = f := by
  ext i
  cases hi : f i <;> simp [decode, encode, hi]

theorem decode_mul (g h : GroupOf W) (i : W) :
    decode (g * h) i = (decode g i ^^ decode h i) := by
  have aux : ∀ a b : ZMod 2, decide (a + b ≠ 0) = (decide (a ≠ 0) ^^ decide (b ≠ 0)) :=
    by decide
  exact aux (g.toAdd i) (h.toAdd i)

/-- Number of witnesses at this input. -/
def count [Fintype W] (f : W → Bool) := (accepting f).card

theorem count_pos [Fintype W] (f : W → Bool) : 0 < count f ↔ ∃ i, f i = true := by
  simp [count, accepting, card_pos, Finset.Nonempty]

def born [Fintype W] (f : W → Bool) := prob (select Prod.snd) (verifierState f)

theorem born_eq [Fintype W] (f : W → Bool) : born f = (count f : ℝ) / Fintype.card W :=
  born_probability f

theorem born_mass [Fintype W] [Nonempty W] (f : W → Bool) :
    (Fintype.card W : ℝ) * born f = count f := by
  rw [born_eq, mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card W : ℝ) ≠ 0)]

variable [DecidableEq W]

/-- A single phase flip for every accepting witness, bundled as a representation. -/
def representation [Fintype W] : GroupOf W →* GL W ℂ :=
  MonoidHom.toHomUnits (M := Matrix W W ℂ)
    { toFun := fun g => diagonal fun i => if decode g i then -1 else 1
      map_one' := by
        change (diagonal fun i : W => if decide ((0 : ZMod 2) ≠ 0) then (-1 : ℂ) else 1) = 1
        simp
      map_mul' := by
        intro g h
        rw [diagonal_mul_diagonal]
        congr 1
        funext i
        rw [decode_mul]
        cases decode g i <;> cases decode h i <;> simp }

def matrix (f : W → Bool) : Matrix W W ℂ :=
  diagonal fun i => if f i then -1 else 1

@[simp] theorem representation_val [Fintype W] (g : GroupOf W) :
    (representation g).val = matrix (decode g) := rfl

/-- The extra basis label gives rank one even for a rejecting table. -/
def pointed (f : W → Bool) : Matrix (Option W) (Option W) ℂ :=
  diagonal fun i => match i with
    | none => 1
    | some w => if f w then 1 else 0

variable [Fintype W]

theorem rank_difference (f : W → Bool) : (1 - matrix f).rank = count f := by
  classical
  rw [matrix, ← diagonal_one, diagonal_sub, rank_diagonal, Fintype.card_subtype]
  unfold count accepting
  congr 1
  exact filter_congr fun i _ => by cases f i <;> norm_num

theorem rank_pointed (f : W → Bool) : (pointed f).rank = count f + 1 := by
  classical
  rw [pointed, rank_diagonal, Fintype.card_subtype, card_filter, Fintype.sum_option,
    count, accepting, card_filter, add_comm]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i _
    cases e : f i <;> simp [e]
  · norm_num

theorem trace_eq (f : W → Bool) :
    (matrix f).trace = (Fintype.card W : ℂ) - 2 * count f := by
  rw [matrix, trace_diagonal, count, accepting, card_filter, Nat.cast_sum,
    Finset.mul_sum, ← nsmul_one (Fintype.card W : ℕ) (A := ℂ)]
  rw [← card_univ, ← sum_const, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases f i <;> norm_num

/-- Local reciprocal Euler factor before inversion. -/
theorem local_factor (f : W → Bool) (z : ℂ) :
    (1 - z • matrix f).det =
      (1 + z) ^ count f * (1 - z) ^ (Fintype.card W - count f) := by
  rw [matrix, ← diagonal_one, ← diagonal_smul, diagonal_sub, det_diagonal]
  have h (i : W) : 1 - (z • (fun j => if f j then (-1:ℂ) else 1)) i =
      if f i then 1 + z else 1 - z := by
    cases e : f i <;> simp [e]
  simp_rw [h]
  rw [prod_ite, prod_const, prod_const, count, accepting]
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset W)) (fun i => f i = true)
  rw [card_univ] at hcard
  rw [← hcard, Nat.add_sub_cancel_left]

theorem trace_born [Nonempty W] (f : W → Bool) :
    (matrix f).trace = (Fintype.card W : ℂ) * (1 - 2 * (born f : ℂ)) := by
  have h := congrArg Complex.ofReal (born_mass f)
  push_cast at h
  rw [trace_eq, ← h]
  ring

theorem transfer [Nonempty W] (f : W → Bool) :
    (Fintype.card W : ℝ) * born f = count f ∧
    ((representation (encode f)).val).trace = (Fintype.card W : ℂ) - 2 * count f ∧
    (1 - (representation (encode f)).val).rank = count f ∧
    IsLeast {d | Carries (pointed f) d} (count f + 1) := by
  rw [representation_val, decode_encode, ← rank_pointed f]
  exact ⟨born_mass f, trace_eq f, rank_difference f,
    carries_rank _, fun _ h => Carries.lower h⟩

theorem price_eq {E : Type*} [PseudoMetricSpace E] (x y : E) (f : W → Bool) :
    twoSitePrice x y (pointed f) = dist x y * bits (count f + 1) := by
  rw [twoSitePrice, rank_pointed]

theorem price_pos_iff {E : Type*} [PseudoMetricSpace E] {x y : E} (hxy : 0 < dist x y)
    (f : W → Bool) : 0 < twoSitePrice x y (pointed f) ↔ ∃ i, f i = true := by
  rw [price_eq, ← count_pos]
  constructor
  · intro h
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_add, bits_one, mul_zero] at h
    exact h.false
  · exact fun h => mul_pos hxy (bits_pos (by omega))

open scoped Classical in
/-- An exact instance of the cycle-return formula. Each factor is a Born
expectation at the corresponding return element. -/
theorem induced_trace [Nonempty W] {G : Type*} [Group G] {H : Subgroup G}
    [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] (s : CosetSection H)
    (u : H →* GroupOf W) (g : G) :
    (s.induce (representation.comp u) g).val.trace =
      ∏ q : Cycles (inputSlots (G ⧸ H) g), (Fintype.card W : ℂ) *
        (1 - 2 * (born (decode (u (s.transition (g ^ cycleLength q) q.out))) : ℂ)) := by
  rw [s.induce_character]
  exact prod_congr rfl fun _ _ => trace_born _

end QGCT.Phase
