module

public import QGCT.Gap.Greedy
public import QGCT.Gap.CliqueGap

/-!
# The sharp 9/8 distortion bound for graph disjunction pools

From a two-fold cover select every vertex of weight at least two.
All remaining edges have two endpoints of weight one, so the greedy
inequality applies on exactly those vertices. Keeping track of the
strict savings from high weights will also constrain equality.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {G : Graph n} {a : Fin n → ℕ}

def high (a : Fin n → ℕ) := univ.filter (fun i => 2 ≤ a i)
def middle (a : Fin n → ℕ) := univ.filter (fun i => a i = 1)

@[simp] theorem mem_high {i : Fin n} : i ∈ high a ↔ 2 ≤ a i := by simp [high]

@[simp] theorem mem_middle {i : Fin n} : i ∈ middle a ↔ a i = 1 := by simp [middle]

theorem cover_weight (a : Fin n → ℕ) :
    2 * (high a).card + (middle a).card ≤ ∑ i, a i := by
  have h (i : Fin n) : 2 * (if 2 ≤ a i then 1 else 0) + (if a i = 1 then 1 else 0) ≤ a i := by
    split_ifs <;> omega
  simpa only [high,middle,sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id] using
    (sum_le_sum (s := univ) (fun i _ => h i))

theorem VertexCover.middle_supported (ha : VertexCover G 2 a) :
    Supported (away G (high a)) (middle a) := by
  intro D hd
  obtain ⟨hg,hn⟩ := mem_filter.mp hd
  have h := ha D hg
  obtain ⟨i,j,hij,he⟩ := card_eq_two.mp D.property
  rw [he,sum_pair hij] at h
  rw [he,disjoint_left] at hn
  have hi := hn (mem_insert_self i {j})
  have hj := hn (mem_insert_of_mem (mem_singleton_self j))
  rw [mem_high] at hi hj
  rw [he,insert_subset_iff,singleton_subset_iff,mem_middle,mem_middle]
  omega

theorem near_touches (G : Graph n) (V : Finset (Fin n)) : Touches (near G V) V :=
  fun _ hd => not_disjoint_iff.mp (mem_filter.mp hd).2

theorem VertexCover.round_one (ha : VertexCover G 2 a) :
    16 * integerCost (triples G) 1 + 2 * (high a).card + 2 * (near G (high a)).card ≤
      9 * (∑ i, a i) + 2 * G.card := by
  obtain ⟨C,hc,hb⟩ := greedy ha.middle_supported
  have hu := (hc.glue (near_touches G (high a))).upper
  have hd := card_union_le C (high a)
  have he := away_near G (high a)
  have hw := cover_weight a
  omega

theorem graph_round (G : Graph n) :
    16 * integerCost (triples G) 1 ≤ 9 * integerCost (triples G) 2 + 2 * G.card := by
  obtain ⟨a,ha,he⟩ := vertex_attained G 2
  have h := ha.round_one
  omega

theorem graph_cost_bound (G : Graph n) :
    16 * poolCost (edgePool G) ≤ 9 * batchCost (edgePool G) 2 := by
  rw [edgePool,ordinary_exact,integer_exact,triples_card]
  have h := graph_round G
  omega

theorem graph_ratio (G : Graph n) :
    8 * (poolCost (edgePool G) : ℝ) ≤ 9 * maximumPrice (edgePool G) := by
  have h : 16 * (poolCost (edgePool G) : ℝ) ≤ 9 * (batchCost (edgePool G) 2 : ℝ) :=
    by exact_mod_cast graph_cost_bound G
  linarith only [h,graph_two_optimal G]

theorem graph_sharp (c : ℝ) :
    (∀ (n : ℕ) (G : Graph n), (poolCost (edgePool G) : ℝ) ≤ c * maximumPrice (edgePool G)) ↔
      9/8 ≤ c := by
  constructor
  · intro h
    have hu : (poolCost (fourPool 1) : ℝ) ≤ c * maximumPrice (fourPool 1) := h _ (cliques 4 1)
    rw [four_cost,four_price] at hu
    push_cast at hu
    linarith
  intro h n G
  have hp : 0 ≤ maximumPrice (edgePool G) := by
    have hh : 0 ≤ (batchCost (edgePool G) 2 : ℝ) := Nat.cast_nonneg _
    linarith only [hh,graph_two_optimal G]
  exact le_trans (by linarith only [graph_ratio G]) (mul_le_mul_of_nonneg_right h hp)

end QGCT.Gap.Cover
