module

public import QGCT.Gap.DualStep
public import QGCT.Gap.ExponentialPeriod

/-!
# Sharp integral gate budgets

Every positive multiple of 2^k admits an attaining price. The price
is explicitly a weighted sum of target presence and witness presence.
Thus the exponential obstruction is identical for exact finite batches
and exact integral gate budgets.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n k b : ℕ} {F : Family n} {D : Pair n}

theorem dyadic_step (k : ℕ) :
    rootCount (2^(k+1)) (k+1) + rootCount (2^k) k = 2^k ∧
    pairBudget (2^(k+1)) (k+1) =
      2 * pairBudget (2^k) k + 2^(k+1) + rootCount (2^(k+1)) (k+1) := by
  obtain ⟨a,b,ha,_,_,h⟩ := dyadic_coefficients k
  have hr : rootCount (2^k) k = a := by simpa using (h 1).1
  have hb : pairBudget (2^k) k = b := by simpa using (h 1).2
  have hs : 2^(k+1) = 2*2^k := by rw [pow_succ,Nat.mul_comm]
  constructor
  · rw [hr,rootCount,hs,(h 2).1]
    omega
  · rw [hb,pairBudget,hs,(h 2).2]

theorem Ladder.dual (h : Ladder k F D) (r t : ℕ) :
    ∃ w, Reserved F D ((r+t)*2^k) (t*2^k) w ∧
      (∑ T ∈ F, w T) + t * rootCount (2^k) k = (r+t) * pairBudget (2^k) k := by
  induction h generalizing r t with
  | base D =>
    refine ⟨fun _ => 0,fun P => ?_,by simp [rootCount,pairBudget]⟩
    simp [pairLoad]
    split_ifs <;> omega
  | @step k F g _ hf ih =>
    obtain ⟨w,hw,hh⟩ := ih (r + 2*t) r
    have he : (r + 2*t + r)*2^k = (r+t)*2^(k+1) := by rw [pow_succ]; ring
    rw [he] at hw
    have hi := g.reserve_step (e := (r + 2*t)*2^k) (c := t*2^(k+1))
      hf hw (by rw [pow_succ]; ring) (by rw [pow_succ]; ring)
    refine ⟨_,hi,?_⟩
    obtain ⟨ha,hb⟩ := dyadic_step k
    rw [g.append_weight hf,hb]
    have hm := congrArg (fun x : ℕ => r*x) ha
    rw [pow_succ] at hm ⊢
    linarith only [hm,hh]

theorem Ladder.price_exists (h : Ladder k F D) (m : ℕ) :
    ∃ p : SubmodPrice n (m*2^k), p.value (outputs F) = ladderCost k (m*2^k) := by
  obtain ⟨w,hw,he⟩ := h.dual m 0
  simp only [zero_mul,add_zero] at hw he
  refine ⟨hw.capacity.price,?_⟩
  rw [hw.capacity.price_value,h.card,he,ladderCost_scale,ladderCost]
  ring

theorem Ladder.budget_iff (h : Ladder k F D) (hb : 0 < b) :
    (∃ p : SubmodPrice n b, (p.value (outputs F) : ℝ) / b = maximumPrice (outputs F)) ↔
      2^k ∣ b := by
  constructor
  · rintro ⟨p,hp⟩
    exact h.budget_dvd p hb hp
  rintro ⟨m,rfl⟩
  rw [Nat.mul_comm (2^k)] at hb ⊢
  obtain ⟨p,hp⟩ := h.price_exists m
  refine ⟨p,?_⟩
  rw [hp,← h.batch,div_eq_iff (Nat.cast_pos.mpr hb : (0 : ℝ) < _).ne',
    mul_comm (maximumPrice (outputs F))]
  exact (h.period _).mpr (dvd_mul_left _ _)

theorem exponential_exactness (k : ℕ) :
    ∃ F : Family (2*k+2), F.card = 3*k ∧ poolCost (outputs F) = 4*k + (k+1)/2 ∧
      (∀ N, batchCost (outputs F) N = ladderCost k N) ∧
      (2 : ℝ)^k * maximumPrice (outputs F) = ladderCost k (2^k) ∧
      (∀ N : ℕ, (batchCost (outputs F) N : ℝ) = N * maximumPrice (outputs F) ↔ 2^k ∣ N) ∧
      ∀ b : ℕ, 0 < b →
        ((∃ p : SubmodPrice (2*k+2) b, (p.value (outputs F) : ℝ) / b =
          maximumPrice (outputs F)) ↔ 2^k ∣ b) := by
  obtain ⟨F,_,_,_,h,_,_,_⟩ := ladder_exists k (2*k+2) le_rfl
  exact ⟨F,h.card,h.cost,h.batch,h.price,h.period,fun _ => h.budget_iff⟩

end QGCT.Gap.Cover
