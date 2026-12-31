module

public import QGCT.Gap.TwistApproximation
public import QGCT.Gap.TwistDemand

/-!
# Independent losses on the two sides at all small scales

One three-input disjunction pool has an integral optimal rate.
Up to independent exponential cutoffs both the cost of a batch
and every integer price differ from the rate by a linear number
of gate units. The statement includes every finite reserve.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.TwoSided

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Separate Separate.Lists.Dyadic.Twist

variable {r s n d b N : ℕ} {F : Family n}

abbrev Dim (r s : ℕ) := Chain.Size (Steps r) + Lists.Dyadic.Size (Steps s)

structure Profile (F : Family n) (d r s : ℕ) : Prop where
  count : F.card ≤ 384*r + 272*s + 42
  rate : d = F.card + 176*r + 128*s + 20
  maximum : maximumPrice (outputs F) = d
  sizes : ∀ R N, Slices.Cut.reserveCost (outputs F) R N = N*d ↔ 2^(16*r+1) ∣ N
  budgets : ∀ b, 0 < b → (Block.Attains F b ↔ 2^(16*s+1) ∣ b)
  primal : ∀ R N, 0 < N → N ≤ 2^r →
    3*(N*d)+r < 3*Slices.Cut.reserveCost (outputs F) R N
  dual : ∀ b, 0 < b → b ≤ 2^s → ∀ p : SubmodPrice n b,
    4*p.value (outputs F)+s < 4*(b*d)

theorem independent (hr : 0 < r) (hs : 0 < s) :
    ∃ (F : Family (Dim r s)) (d : ℕ), Profile F d r s := by
  obtain ⟨o,h⟩ := hard hr
  obtain ⟨z,g⟩ := hard hs
  let A := Chain.Strip.twisted o
  let B := variant z
  have ha : maximumPrice (outputs A.family) = A.base := Chain.Strip.maximum h.starts
  have hb : maximumPrice (outputs B.family) = B.size := maximum g.starts
  have he (N) : batchCost (outputs B.family) N = N*B.size := by
    simpa only [Slices.Cut.reserve_zero] using B.reserve hb 0 N
  refine ⟨Block.direct A.family B.family,A.base + B.size,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Block.card]
    have ht : B.family.card = 17*(16*s+1)-1 := count z
    have hu : A.family.card ≤ 24*(16*r+1) + 2 := A.count
    omega
  · rw [Block.card,Chain.Strip.base,Chain.index_size]
    have ht : B.size = B.family.card + 8*(16*s+1) := by
      rw [Lists.Graph.size]
      simp [Lists.Dyadic.Edge,Steps,Nat.mul_comm]
    unfold Steps at *
    omega
  · rw [Block.maximum,ha,hb,Nat.cast_add]
  · intro R N
    rw [Polarity.reserve_original,Block.batch,he,mul_add,add_left_inj]
    exact Chain.Strip.batch h.starts N
  · intro b hp
    rw [Block.attains hp,and_iff_right (Chain.Strip.all_budgets h.starts hp)]
    exact Lists.Dyadic.Twist.budget g.starts hp
  · intro R N hp hl
    rw [Polarity.reserve_original,Block.batch,he,mul_add]
    have ht := Chain.Strip.loss h hp hl R
    rw [Polarity.reserve_original] at ht
    unfold A
    omega
  intro b hp hl p
  have hu : Block.Pays (Block.direct A.family B.family) b (p.value _) :=
    ⟨p,le_rfl⟩
  obtain ⟨l,u,hl',⟨q,hq⟩,hh⟩ := Block.pays.mp hu
  have hv : l ≤ A.base*b := by
    have ht := hl'.le hp
    rw [ha,div_le_iff₀ (Nat.cast_pos.mpr hp)] at ht
    exact_mod_cast ht
  have ht := g.loss hp hl q
  rw [mul_add,mul_comm b,mul_comm b]
  change 4*q.value (outputs B.family) + s < 4*(B.size*b) at ht
  omega


theorem Profile.ordinary (h : Profile F d r s) :
    3*d+r < 3*poolCost (outputs F) := by
  simpa only [Slices.Cut.reserve_zero,batchCost_one,one_mul] using
    h.primal 0 1 Nat.one_pos (Nat.two_pow_pos _)

theorem Profile.combined (h : Profile F d r s) (hb : 0 < b) (hr : b ≤ 2^r)
    (hs : b ≤ 2^s) (R : ℕ) (p : SubmodPrice n b) :
    12*p.value (outputs F) + 4*r + 3*s < 12*Slices.Cut.reserveCost (outputs F) R b := by
  have := h.primal R b hb hr
  have := h.dual b hb hs p
  omega

theorem sharp (hr : 0 < r) :
    ∃ (F : Family (Dim r r)) (d : ℕ), Profile F d r r ∧
      (∀ b, 0 < b → b ≤ 2^r → ∀ R (p : SubmodPrice (Dim r r) b),
        1200*p.value (outputs F)+F.card < 1200*Slices.Cut.reserveCost (outputs F) R b) ∧
      ∀ b, ∃ p : SubmodPrice (Dim r r) b, ∀ R,
        (Slices.Cut.reserveCost (outputs F) R b : ℝ) ≤
          (p.value (outputs F) : ℝ) + F.card*(2-Real.sqrt 3+8/27) := by
  obtain ⟨F,d,h⟩ := independent hr hr
  refine ⟨F,d,h,?_,?_⟩
  · intro b hb hl R p
    have := h.combined hb hl hl R p
    have := h.count
    omega
  intro b
  obtain ⟨p,_,hp⟩ := Priority.joint F b
  exact ⟨p,hp⟩

end QGCT.Gap.Cover.TwoSided
