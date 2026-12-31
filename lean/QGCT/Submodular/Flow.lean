module

public import QGCT.Submodular.Resampling

/-!
# A common mass assignment for a finite transition system

A state has at most B forward updates. A second relation lists possible
children, with each child having at most B parents. An arbitrary binary
map joins children of a common parent. The number of nodes, degrees in
the opposite directions, and number of collisions are unrestricted.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace QGCT.Balance

variable {P : Type*} [Fintype P]

structure System (P : Type*) [Fintype P] (B : ℝ) where
  forward : P → Finset P
  child : P → Finset P
  merge : P → P → P
  pos : 0 < B
  out (s) : ((forward s).card : ℝ) ≤ B
  back (t) : ((univ.filter fun s => t ∈ child s).card : ℝ) ≤ B

namespace System

variable {B : ℝ} (G : System P B) (e : ℝ)

def deletion (a : P → ℝ) (s : P) := ∑ t ∈ G.child s, a t

def growth (a : P → ℝ) (r : P) :=
  ∑ s, ∑ t ∈ G.forward s, point t (a s) r

def pairing (a : P → ℝ) (r : P) :=
  ∑ s, ∑ t ∈ G.child s, ∑ u ∈ G.child s,
    point (G.merge t u) (joint (G.child s) e a t u) r

def flow (a : P → ℝ) := G.deletion a + G.growth a + G.pairing e a

theorem sum_back {a : P → ℝ} (ha : 0 ≤ a) :
    ∑ s, ∑ t ∈ G.child s, a t ≤ B * ∑ t, a t := by
  have hr (s) : ∑ t ∈ G.child s, a t = ∑ t, if t ∈ G.child s then a t else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [hr]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro t _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (G.back t) (ha t)

theorem dev_deletion (a b : P → ℝ) :
    dev (G.deletion a) (G.deletion b) ≤ B * dev a b := by
  refine le_trans ?_ (G.sum_back (a := fun t => |a t-b t|) fun _ => abs_nonneg _)
  apply sum_le_sum
  intro s _
  rw [deletion, deletion, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

theorem dev_growth (a b : P → ℝ) :
    dev (G.growth a) (G.growth b) ≤ B * dev a b := by
  unfold growth
  refine le_trans (dev_sum univ _ _) ?_
  rw [dev, mul_sum]
  apply sum_le_sum
  intro s _
  refine le_trans (dev_sum (G.forward s) _ _) ?_
  simp only [dev_point, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (G.out s) (abs_nonneg _)

variable {e}

theorem dev_pairing (he : 0 < e) {a b : P → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dev (G.pairing e a) (G.pairing e b) ≤ 3 * (B * dev a b) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (G.sum_back (a := fun t => |a t-b t|) fun _ => abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3))
  unfold pairing
  refine le_trans (dev_sum univ _ _) ?_
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  refine le_trans (dev_sum (G.child s) _ _) ?_
  refine le_trans ?_ (resampling_bound (G.child s) he ha hb)
  apply sum_le_sum
  intro t _
  refine le_trans (dev_sum (G.child s) _ _) ?_
  simp only [dev_point, le_refl]

theorem deletion_nonneg {a : P → ℝ} (ha : 0 ≤ a) : 0 ≤ G.deletion a :=
  fun _ => sum_nonneg fun t _ => ha t

theorem growth_nonneg {a : P → ℝ} (ha : 0 ≤ a) : 0 ≤ G.growth a :=
  fun _ => sum_nonneg fun s _ => sum_nonneg fun t _ => point_nonneg t (ha s) _

theorem pairing_nonneg (he : 0 < e) {a : P → ℝ} (ha : 0 ≤ a) : 0 ≤ G.pairing e a :=
  fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    point_nonneg _ (joint_nonneg _ he ha _ _) _

theorem isUpdate (he : 0 < e) : Update (G.flow e) (8*B) where
  positive := mul_pos (by norm_num) G.pos
  nonneg a ha i := add_nonneg (add_nonneg (G.deletion_nonneg ha i) (G.growth_nonneg ha i))
    (G.pairing_nonneg he ha i)
  zero := by
    ext i
    simp [flow, deletion, growth, pairing, point, joint]
  bound a b ha hb := by
    unfold flow
    refine le_trans (dev_add _ _ _ _) ?_
    have h := (dev_add _ _ _ _).trans (add_le_add (G.dev_deletion a b) (G.dev_growth a b))
    linarith only [h, G.dev_pairing he ha hb, mul_nonneg G.pos.le (dev_nonneg a b)]

theorem lower_growth {a : P → ℝ} (ha : 0 ≤ a) {s t} (ht : t ∈ G.forward s) :
    a s ≤ G.growth a t := by
  unfold growth
  refine le_trans ?_ (single_le_sum (fun i _ =>
    sum_nonneg fun j _ => point_nonneg j (ha i) t) (mem_univ s))
  simpa only [point_self] using
    (single_le_sum (f := fun j => point j (a s) t) (fun j _ => point_nonneg j (ha s) t) ht)

theorem lower_pairing (he : 0 < e) {a : P → ℝ} (ha : 0 ≤ a) {s t u}
    (ht : t ∈ G.child s) (hu : u ∈ G.child s) :
    joint (G.child s) e a t u ≤ G.pairing e a (G.merge t u) := by
  let f := fun s t' u' => point (G.merge t' u') (joint (G.child s) e a t' u') (G.merge t u)
  have hn (s t u) : 0 ≤ f s t u := point_nonneg _ (joint_nonneg _ he ha _ _) _
  have hh : joint (G.child s) e a t u = f s t u := (point_self _ _).symm
  rw [hh]
  exact le_trans (single_le_sum (fun j _ => hn s t j) hu)
    (le_trans (single_le_sum (fun i _ => sum_nonneg fun j _ => hn s i j) ht)
      (single_le_sum (f := fun l => ∑ i ∈ G.child l, ∑ j ∈ G.child l, f l i j)
        (fun l _ => sum_nonneg fun i _ => sum_nonneg fun j _ => hn l i j)
        (mem_univ s)))

end System
end QGCT.Balance
