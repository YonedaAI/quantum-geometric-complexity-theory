module

public import QGCT.Gap.DenTogether
public import QGCT.Gap.DenBudget
public import QGCT.Gap.BackgroundAntitone
public import QGCT.Gap.InversionBudget

/-!
# Independently specified exponential periods and price budgets

Two nonnegative integer parameters control the first optimal
batch and the least price budget independently. The common
optimum is integral. All outputs are three-input disjunctions,
and the same behavior holds for antitone outputs of arity at
most three.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Block

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m d b N a : ℕ} {F G : Family n} {H : Family m} {T : Triple n} {D : Pair n}

open Separate Slices.Cut

theorem unit (h : Attains F 1) (hb : 0 < b) : Attains F b := by
  obtain ⟨p,hp⟩ := h
  simp only [Nat.cast_one,div_one] at hp
  have ha : Attains F (1*b) := by
    refine ⟨Slices.scalePrice p b,?_⟩
    simp only [Slices.scalePrice,Nat.cast_mul,one_mul,hp]
    exact mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hb).ne'
  rwa [one_mul] at ha

theorem chain_attains (k : ℕ) (hb : 0 < b) : Attains (Chain.requests k) b := by
  obtain ⟨p,hp⟩ := Chain.integral k
  exact unit ⟨p,by rw [Chain.maximum,hp,Nat.cast_one,div_one]⟩ hb

theorem chain_efficient (k N : ℕ) : Efficient (Chain.requests k) N ↔ 2^k ∣ N := by
  rw [Efficient,Chain.maximum,← Nat.cast_mul,Nat.cast_inj,Chain.period]

theorem list_efficient (k N : ℕ) : Efficient (Lists.Dyadic.graph k).family N := by
  have h := Lists.Dyadic.reserve k 0 N
  rw [reserve_zero] at h
  rw [Efficient,Lists.Dyadic.maximum,h,Nat.cast_mul]

abbrev Dim (k l : ℕ) := (17*k+4)+(7*l+4)

def family (k l : ℕ) : Family (Dim k l) :=
  direct (Chain.requests k) (Lists.Dyadic.graph l).family

theorem count (k l : ℕ) : (family k l).card ≤ 24*k + 17*l + 2 := by
  rw [family,card,Lists.Dyadic.request_size]
  have := Chain.request_size k
  omega

theorem price (k l : ℕ) :
    maximumPrice (outputs (family k l)) = ↑((family k l).card + 11*k + 8*l + 1 : ℕ) := by
  rw [family,maximum,Chain.maximum,Lists.Dyadic.maximum,Lists.Dyadic.graph_size,card,
    Chain.totalCost,Chain.index_size,← Nat.cast_add]
  congr 1
  omega

theorem periods (k l N : ℕ) : Efficient (family k l) N ↔ 2^k ∣ N := by
  rw [family,efficient,chain_efficient,and_iff_left (list_efficient l N)]

theorem reserves (k l R N : ℕ) :
    (reserveCost (outputs (family k l)) R N:ℝ) =
      N*maximumPrice (outputs (family k l)) ↔ 2^k ∣ N := by
  rw [Polarity.reserve_original]
  exact periods k l N

theorem budgets (k l : ℕ) (hb : 0 < b) : Attains (family k l) b ↔ 2^l ∣ b := by
  rw [family,attains hb,and_iff_right (chain_attains k hb)]
  exact Lists.Dyadic.budget l hb

theorem independent (k l : ℕ) :
    ∃ F : Family (Dim k l), Nat.card (outputs F) ≤ 24*k + 17*l + 2 ∧
      maximumPrice (outputs F) = ↑(F.card + 11*k + 8*l + 1 : ℕ) ∧
      (∀ R N : ℕ, ((reserveCost (outputs F) R N : ℝ) = N*maximumPrice (outputs F) ↔
        2^k ∣ N)) ∧
      ∀ b : ℕ, 0 < b →
        ((∃ p : SubmodPrice (Dim k l) b, (p.value (outputs F):ℝ)/b = maximumPrice (outputs F)) ↔
          2^l ∣ b) := by
  exact ⟨family k l,by rw [Chain.outputs_size]; exact count k l,price k l,
    reserves k l,fun _ => budgets k l⟩

theorem antitone_independent (k l : ℕ) :
    ∃ S : Pool (Dim k l), Nat.card S ≤ 41*k + 24*l + 10 ∧
      (∀ f ∈ S, Antitone f ∧
        ((Slices.Support.support f).card = 1 ∨ (Slices.Support.support f).card = 3)) ∧
      maximumPrice S = ↑(Nat.card S + 11*k + 8*l + 1 : ℕ) ∧
      (∀ R N : ℕ, ((reserveCost S R N : ℝ) = N*maximumPrice S ↔ 2^k ∣ N)) ∧
      ∀ b : ℕ, 0 < b →
        ((∃ p : SubmodPrice (Dim k l) b, (p.value S:ℝ)/b = maximumPrice S) ↔ 2^l ∣ b) := by
  have hs := Polarity.decreasing_shift (family k l)
  refine ⟨Polarity.decreasing (family k l),?_,Polarity.decreasing_members _,?_,?_,?_⟩
  · rw [Polarity.decreasing_card]
    have := count k l
    unfold Dim
    omega
  · rw [hs.price,price,Polarity.decreasing_card,← Nat.cast_add]
    congr 1
    omega
  · intro R N
    rw [hs.reserve,hs.price,Nat.cast_add,Nat.cast_mul,mul_add,add_left_inj]
    exact reserves k l R N
  exact fun _ hb => (hs.budgets hb).trans (budgets k l hb)

end QGCT.Gap.Cover.Block
