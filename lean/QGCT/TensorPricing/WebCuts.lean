module

public import QGCT.TensorPricing.WebPartition

/-!
# Bipartitions and the cost of varying a scalar potential

Every cut which isolates one marked site has capacity at least the log
of the number of labels. The conclusion extends to the total variation
of any nonnegative potential that isolates the site at its peak.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset
open Real (log)

namespace QGCT.TensorPricing.Web
open Channel Triangle Coarea

variable {V E K : Type*} {r : ℕ} (W : Web V E K r)

theorem refine_cut (hm : Function.Injective W.mark) (s : V → Bool) (i : Fin 3)
    (hs : ∀ j, s (W.mark j) = false ↔ i = j) :
    ∃ c, W.Separates c ∧ ∀ v, c v = i ↔ s v = false := by
  obtain ⟨j,hj⟩ := exists_ne i
  let g := Function.extend W.mark id (fun _ => j)
  let c := fun v => if s v = false then i else if g v = i then j else g v
  refine ⟨c,?_,?_⟩
  · intro t
    have he : g (W.mark t) = t := hm.extend_apply _ _ t
    by_cases h : i = t
    · simp [c, hs, h]
    · simp [c, hs, he, h, Ne.symm h]
  · intro v
    unfold c
    split_ifs <;> simp_all

variable [Fintype E]

def capacity (s : V → Bool) : ℝ :=
  ∑ e, if s (W.src e) ≠ s (W.dst e) then log (W.dim e) else 0

def variation (f : V → ℝ) : ℝ :=
  ∑ e, |f (W.src e) - f (W.dst e)| * log (W.dim e)

def boundary (c : V → Fin 3) (i : Fin 3) : ℝ :=
  ∑ e, if decide (c (W.src e) = i) ≠ decide (c (W.dst e) = i)
    then log (W.dim e) else 0

theorem boundary_eq {s : V → Bool} {c : V → Fin 3} {i : Fin 3}
    (hc : ∀ v, c v = i ↔ s v = false) : W.boundary c i = W.capacity s := by
  refine sum_congr rfl fun e _ => ?_
  simp only [hc]
  cases s (W.src e) <;> cases s (W.dst e) <;> simp

theorem variation_eq (f : V → ℝ) [Fintype V] (hf : ∀ v, 0 ≤ f v) :
    W.variation f = ∑ t ∈ levels f, gap (levels f) t * W.capacity (below f t) := by
  simp only [capacity, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [edge_expansion (level_pos f) (mem_levels f hf (W.src e)) (mem_levels f hf (W.dst e)),
    sum_mul]
  refine sum_congr rfl fun t _ => ?_
  unfold below
  split <;> simp_all

variable [DecidableEq E]

def pair (c : V → Fin 3) (i : Fin 3) : ℕ :=
  ![W.volume c ab * W.volume c ac, W.volume c ab * W.volume c bc,
    W.volume c ac * W.volume c bc] i

theorem volume_pos (c : V → Fin 3) (t : Channel) : (0 : ℝ) < W.volume c t := by
  rw [Nat.cast_pos, W.volume_eq]
  exact prod_pos fun e _ => W.positive e

theorem boundary_log (c : V → Fin 3) (i : Fin 3) :
    W.boundary c i = log (W.pair c i) := by
  have aux (a b : Channel) : log ((W.volume c a:ℝ)*W.volume c b) =
      log (W.volume c a) + log (W.volume c b) :=
    Real.log_mul (W.volume_pos c a).ne' (W.volume_pos c b).ne'
  fin_cases i <;>
    simp [pair, aux, W.log_volume, ← sum_add_distrib] <;>
    refine sum_congr rfl fun e _ => ?_ <;>
    unfold channel <;>
    generalize W.src e = v <;> generalize W.dst e = w <;>
    generalize c v = x <;> generalize c w = y <;>
    fin_cases x <;> fin_cases y <;> simp [tag]

variable [Fintype V] [Field K] {W}

theorem Diagonal.pair_bound (h : W.Diagonal) {c : V → Fin 3} (hc : W.Separates c)
    (i : Fin 3) : r ≤ W.pair c i := by
  have h₀ := h.collapse hc
  fin_cases i
  · exact h₀.cut
  · exact h₀.swapSQ.cut
  · exact h₀.swapPS.swapSQ.cut

theorem Diagonal.cut (h : W.Diagonal) (hr : 0 < r) (hm : Function.Injective W.mark)
    {s : V → Bool} (i : Fin 3) (hs : ∀ j, s (W.mark j) = false ↔ i = j) :
    log r ≤ W.capacity s := by
  obtain ⟨c,hc,he⟩ := W.refine_cut hm s i hs
  rw [← W.boundary_eq he, W.boundary_log]
  exact Real.log_le_log (Nat.cast_pos.mpr hr) (Nat.cast_le.mpr (h.pair_bound hc i))

theorem Diagonal.scalar (h : W.Diagonal) (hr : 0 < r) (hm : Function.Injective W.mark)
    (f : V → ℝ) (i : Fin 3) (hf : ∀ v, 0 ≤ f v) (hu : ∀ v, f v ≤ f (W.mark i))
    (hz : ∀ j, i ≠ j → f (W.mark j) = 0) :
    f (W.mark i)*log r ≤ W.variation f := by
  rw [W.variation_eq f hf, ← total_gap f hf (W.mark i) hu, sum_mul]
  refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
    (h.cut hr hm i ?_) (gap_pos _ (level_pos _ t ht)).le
  intro j
  by_cases h' : i = j
  · subst j
    simp [below, (levels_le _ hu t ht).not_gt]
  · simp [below, hz j h', h', level_pos f t ht]

end QGCT.TensorPricing.Web
