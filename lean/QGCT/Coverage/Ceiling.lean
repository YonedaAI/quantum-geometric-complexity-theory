module

public import QGCT.Coverage.Weights

/-!
# A dimension-free linear ceiling for positive coverage

No assumption is made on the number of tests, total mass, denominators,
or the complexity of deciding membership. The same family must obey the
gate constraints on all Boolean functions of the given arity.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Coverage

variable {Ω : Type*} [Fintype Ω] {n : ℕ}
variable {w : Weights Ω} {A : Ω → Pool n} {c : ℝ}

lemma contribution_bound (A : Pool n) (g h : Fn n) :
    contribution A g h ≤ event A g h (meet g h) +
      𝔼 z, event A z (meet g h) (plus z (meet g h)) := by
  by_cases hh : g ∈ A ∧ h ∈ A
  · simpa [contribution, hh, hh.1, hh.2, event, miss] using gap_le A (meet g h)
  rw [contribution, ite_eq_right hh]
  exact add_nonneg (ind_nonneg _) (expect_nonneg fun _ _ => ind_nonneg _)

namespace Legal

theorem prefix_total {A : Ω → Pool (n+1)} (L : Legal w A c) :
    w.total (fun i => prefixTest (A i)) ≤ 4*c := by
  unfold prefixTest
  apply w.avg_le
  exact fun s => L.xor_test (up (affine n s)) (coord 0)

theorem jump_total {A : Ω → Pool (n+1)} (L : Legal w A c) :
    w.total (fun i => jump (A i)) ≤ 4*c := by
  unfold jump
  apply w.avg_le
  intro g
  apply w.avg_le
  exact fun h => L.mux_test 0 (up g) (up h)

variable (L : Legal w A c)
include L

theorem affine_total : w.total (fun i => affineTest (A i)) ≤ 4*c := by
  unfold affineTest
  apply w.avg_le
  intro s
  apply w.avg_le
  exact fun g => L.xor_test g (affine n s)

theorem product_total : w.total (fun i => productGap (A i)) ≤ 5*c := by
  unfold productGap
  apply w.avg_le
  intro g
  apply w.avg_le
  intro h
  refine le_trans (w.mono (fun i => contribution_bound (A i) g h)) ?_
  rw [w.add]
  have he : w.total (fun i => 𝔼 z, event (A i) z (meet g h) (plus z (meet g h))) ≤ 4*c := by
    apply w.avg_le
    exact fun z => L.xor_test z (meet g h)
  linarith only [L.and_test g h, he]

theorem barrier_total : w.total (fun i => barrier (A i)) ≤ (32 + 2816*n)*c := by
  induction n with
  | zero =>
    refine le_trans (w.mono (fun i => base (A i))) ?_
    rw [w.smul]
    have he : w.total (fun i => affineMiss (A i)) ≤ c := by
      unfold affineMiss
      apply w.avg_le
      exact fun s => L.const (s 0)
    norm_num
    linarith only [he]
  | succ n ih =>
    refine le_trans (w.mono (fun i => scale_step (A i) (L.free i 0))) ?_
    simp only [Weights.add, Weights.smul]
    push_cast
    linarith only [ih L.restrict, L.prefix_total, L.jump_total, L.product_total, L.affine_total]

theorem ceiling (f : Fn n) : w.total (fun i => miss (A i) f) ≤ (40 + 2816*n)*c := by
  refine le_trans (w.mono (fun i => terminal (A i) f)) ?_
  rw [w.add, w.smul]
  have he : w.total (fun i => 𝔼 g, event (A i) g (plus g f) f) ≤ 4*c := by
    apply w.avg_le
    intro g
    have hx := L.xor_test g (plus g f)
    rw [plus_comm g (plus g f), plus_comm g f, plus_cancel] at hx
    rw [plus_comm f g] at hx
    exact hx
  linarith only [L.barrier_total, he]

end Legal
end QGCT.Coverage
