module

public import QGCT.Spans.Probe

/-!
# From the mean price of one linear wire to the price of the whole pool
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

theorem cost_pairs (p : Model n I) (hk : ∀ i, (p.row i).points.card ≤ k)
    (hc : best p k C) :
    ∑ i, reward k (p.row i) * pairChance C (p.row i).points ≤ 1 + 16*2^k := by
  unfold pairChance
  simp only [← Law.scale]
  rw [← Law.sum (draw C) univ
    (fun i x => (draw C).mean fun y =>
      reward k (p.row i) * out C (p.row i).points (bitAnd x.val y.val))]
  apply Law.le_const
  intro x
  rw [← Law.sum (draw C) univ
    (fun i y => reward k (p.row i) * out C (p.row i).points (bitAnd x.val y.val))]
  exact Law.le_const _ (cost_product p hk hc x)

def CheapMean (p : Model n I) (B : ℝ) :=
  ∀ S, inputs n ⊆ S → ∑ i, average (p.row i) S ≤ B

theorem cost_linear (p : Model n I) (hk : ∀ i, (p.row i).points.card ≤ k)
    (hc : best p k C) {B : ℝ} (hb : CheapMean p B) :
    ∑ i, reward k (p.row i) * linearChance C (p.row i).points ≤ B + 16*2^k := by
  unfold linearChance
  simp only [← Law.scale]
  rw [← Law.sum (flat n) univ
    (fun i x => reward k (p.row i) * out C (p.row i).points x.val)]
  refine ((flat n).mono (fun x => probe_fee p hk hc x.val)).trans ?_
  rw [Law.add,Law.const]
  apply add_le_add _ le_rfl
  unfold Model.total
  rw [Law.sum (flat n) univ (fun i x => (p.row i).charge (base C) x.val)]
  exact hb _ (in_base C)

theorem whole (p : Model n I) (hk : ∀ i, (p.row i).points.card ≤ k)
    (hp : 0 < k) {B : ℝ} (hb : CheapMean p B) :
    sumTarget p ≤ 2 + 16*k*(2+B+48*2^k) := by
  obtain ⟨C,hc⟩ := has_best p k
  have he : ∑ i, reward k (p.row i) * chance C (p.row i).points ≤ 2 + B + 48*2^k := by
    simp only [chance,mul_add,sum_add_distrib]
    linarith only [cost_one p hk hc,cost_pairs p hk hc,cost_linear p hk hc hb]
  have hh := sum_le_sum (s := univ) fun i _ => unpaid_chance (p.row i) hp C
  rw [← mul_sum] at hh
  have hv := hh.trans (mul_le_mul_of_nonneg_left he (by positivity))
  linarith only [remaining p hk hp hc,hv]

theorem bound_at (p : Model n I) (hk : ∀ i, (p.row i).points.card ≤ k)
    (hp : 0 < k) (hn : 4*n ≤ 2^d) (m : ℕ) :
    sumTarget p ≤ 2 + 16*k*(2+sparseBound k m d+48*2^k) :=
  whole p hk hp (fun _ hs => uniform_wire p hk hp hn hs m)

end QGCT.Spans
