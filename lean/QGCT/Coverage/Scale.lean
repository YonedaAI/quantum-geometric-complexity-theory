module

public import QGCT.Coverage.Affine

/-!
# Crossing from one input length to the next

A selector of the two restrictions is uniform at the next level.
Thus an abrupt density drop is detected by the selector. A gradual
drop is detected by the middle density lemma. The potential takes a
maximum to pay for the shared affine prefix only once.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Cslib Finset

namespace QGCT.Coverage

variable {n : ℕ}

def mux (c g h : Fn n) : Fn n := fun x => if c x then g x else h x
def join (g h : Fn n) := mux (coord 0) (up g) (up h)

def splitEquiv (n : ℕ) : (Fn n × Fn n) ≃ Fn (n+1) where
  toFun p := join p.1 p.2
  invFun f := (fun x => f (Fin.cons true x), fun x => f (Fin.cons false x))
  left_inv p := by
    ext x <;> simp [join, mux, coord, up]
  right_inv f := by
    funext x
    have he := Fin.cons_self_tail x
    change (if x 0 then f (Fin.cons true (Fin.tail x)) else f (Fin.cons false (Fin.tail x))) = f x
    cases h : x 0 <;> rw [h] at he <;> simp [he]

lemma join_avg (A : Pool (n+1)) :
    𝔼 g, 𝔼 h, ind (join g h ∈ A) = density A := by
  have he := Fintype.expect_equiv (splitEquiv n)
    (fun p => ind (join p.1 p.2 ∈ A)) (fun f => ind (f ∈ A)) fun _ => rfl
  rw [← univ_product_univ, expect_product] at he
  exact he

def jump (A : Pool (n+1)) := 𝔼 g, 𝔼 h, event A (up g) (up h) (join g h)

lemma jump_bound (A : Pool (n+1)) : density (pull A) ^ 2 ≤ density A + jump A := by
  have step (g h : Fn n) : ind (up g ∈ A) * ind (up h ∈ A) ≤
      ind (join g h ∈ A) + event A (up g) (up h) (join g h) := by
    by_cases hg : up g ∈ A <;> by_cases hh : up h ∈ A <;> by_cases he : join g h ∈ A <;>
      norm_num [event, ind, hg, hh, he]
  rw [pow_two, density, Fintype.expect_mul_expect,
    ← join_avg A, jump, ← expect_add_distrib]
  apply expect_le_expect
  intro g _
  rw [← expect_add_distrib]
  exact expect_le_expect fun h _ => step g h

def barrier (A : Pool n) := max (ind (density A ≤ 3/4)) (32 * affineMiss A)

lemma barrier_nonneg (A : Pool n) : 0 ≤ barrier A :=
  (ind_nonneg _).trans (le_max_left _ _)

lemma barrier_low {A : Pool n} (h : density A ≤ 3/4) : 1 ≤ barrier A :=
  (ind_of _ h).ge.trans (le_max_left _ _)

lemma affineMiss_nonneg (A : Pool n) : 0 ≤ affineMiss A :=
  expect_nonneg fun _ _ => ind_nonneg _

lemma affineTest_nonneg (A : Pool n) : 0 ≤ affineTest A :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => ind_nonneg _

lemma prefixTest_nonneg (A : Pool (n+1)) : 0 ≤ prefixTest A :=
  expect_nonneg fun _ _ => ind_nonneg _

lemma jump_nonneg (A : Pool (n+1)) : 0 ≤ jump A :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => ind_nonneg _

theorem scale_step (A : Pool (n+1)) (h : coord 0 ∈ A) :
    barrier A ≤ barrier (pull A) + 16 * prefixTest A + 16 * jump A +
      512 * productGap A + 32 * affineTest A := by
  have pb : 32 * affineMiss A ≤ barrier (pull A) + 16 * prefixTest A := by
    have hu : 32 * affineMiss (pull A) ≤ barrier (pull A) := le_max_right _ _
    linarith only [hu, prefix_bound A h]
  have p := prefixTest_nonneg A
  have j := jump_nonneg A
  have d := productGap_nonneg A
  have t := affineTest_nonneg A
  have b := barrier_nonneg (pull A)
  rw [barrier]
  apply max_le
  · by_cases hA : density A ≤ 3/4
    · rw [ind_of _ hA]
      by_cases prev : density (pull A) ≤ 3/4
      · linarith only [barrier_low prev, p, j, d, t]
      by_cases mid : 1/2 ≤ density A
      · rcases middle_test mid hA with hp | hp
        · linarith only [hp, b, p, j, t]
        · linarith only [hp, affineGap_le A, pb, j, d]
      have high := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) (le_of_not_ge prev) 2
      linarith only [high, jump_bound A, mid, b, p, d, t]
    · rw [ind_not _ hA]
      linarith only [p, j, d, t, b]
  · linarith only [pb, j, d, t]

lemma base (A : Pool 0) : barrier A ≤ 32 * affineMiss A := by
  have he : density A + affineMiss A = 1 := by
    let e : BitString 1 ≃ Fn 0 :=
      { toFun := affine 0
        invFun := fun f _ => f (fun _ => false)
        left_inv := by
          intro s
          funext i
          exact congrArg s (Subsingleton.elim 0 i)
        right_inv := by
          intro f
          funext x
          exact congrArg f (Subsingleton.elim _ x) }
    have heq : (𝔼 s, ind (affine 0 s ∈ A)) = density A :=
      Fintype.expect_equiv e _ _ fun _ => rfl
    rw [← heq, affineMiss, ← expect_add_distrib]
    have eq (s : BitString 1) : ind (affine 0 s ∈ A) + miss A (affine 0 s) = 1 := by
      by_cases hs : affine 0 s ∈ A <;> simp [ind, miss, hs]
    simp_rw [eq]
    exact Fintype.expect_const _
  apply max_le _ le_rfl
  by_cases h : density A ≤ 3/4
  · rw [ind_of _ h]; linarith
  rw [ind_not _ h]
  exact mul_nonneg (by norm_num) (affineMiss_nonneg A)

theorem terminal (A : Pool n) (f : Fn n) :
    miss A f ≤ barrier A + 2 * 𝔼 g, event A g (plus g f) f := by
  by_cases h : density A ≤ 3/4
  · have h1 : miss A f ≤ 1 := by unfold miss ind; split <;> norm_num
    exact h1.trans ((barrier_low h).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (expect_nonneg fun _ _ => ind_nonneg _))))
  exact (target_test (le_of_not_ge h) f).trans (le_add_of_nonneg_left (barrier_nonneg A))

end QGCT.Coverage
