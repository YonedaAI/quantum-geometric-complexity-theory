module

public import QGCT.Masking.QueryVectorEndpoint

/-!
# The number of distinct outputs is charged by both shared resources
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

/-- Count the distinct functions that are not input wires. This
modular price charges each new coordinate exactly once. -/
def distinct (n : ℕ) : SubmodPrice n 1 where
  value S := (S \ inputs n).ncard
  mono _ _ h := Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left h)
  free := by simp
  submod S T := by
    rw [Set.union_sdiff_distrib,show (S ∩ T) \ inputs n =
        (S \ inputs n) ∩ (T \ inputs n) by ext x;simp;tauto,
      Set.ncard_union_add_ncard_inter]
  step S o v _ := by
    apply le_trans _ (Set.ncard_insert_le (applyGate o v) (S \ inputs n))
    refine Set.ncard_le_ncard ?_
    rintro f ⟨hf,hf'⟩
    exact Set.mem_insert_iff.mpr ((Set.mem_insert_iff.mp hf).imp_right fun hs => ⟨hs,hf'⟩)

theorem pool_count (S : Pool n) : S.ncard ≤ n + ⌈maximumPrice S⌉₊ := by
  have hu : S ⊆ inputs n ∪ (S \ inputs n) := by
    intro f hf
    exact or_iff_not_imp_left.mpr fun h => ⟨hf,h⟩
  have hh : (inputs (U:=Bool) n).ncard ≤ n := by
    rw [inputs,← Set.image_univ]
    exact (Set.ncard_image_le ..).trans (by simp)
  have hl : ((S \ inputs n).ncard:ℝ) ≤ maximumPrice S := by
    simpa [distinct] using price_le_maximum (distinct n) (by decide) S
  exact (Set.ncard_le_ncard hu).trans ((Set.ncard_union_le ..).trans
    (Nat.add_le_add hh (by exact_mod_cast hl.trans (Nat.le_ceil _))))

inductive Mode where
  | gates
  | prices

def Mode.cost (π : Mode) (S : Pool n) : ℕ :=
  match π with
  | gates => poolCost S
  | prices => ⌈maximumPrice S⌉₊

def Mode.scalar (π : Mode) (f : BooleanFunction n) := π.cost {f}

theorem Mode.count (π : Mode) (S : Pool n) : S.ncard ≤ n + π.cost S := by
  cases π with
  | prices => exact pool_count S
  | gates => exact (pool_count S).trans (Nat.add_le_add_left (Nat.ceil_le.mpr (maximum_cost S)) _)

theorem Mode.mono (π : Mode) {S T : Pool n} (h : S⊆T) : π.cost S ≤ π.cost T := by
  cases π with
  | gates => exact (optimalPrice n).mono h
  | prices =>
    apply Nat.ceil_mono
    obtain ⟨b,hb,P,hP⟩ := maximumPrice_attained S
    rw [← hP]
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (P.mono h)) (by positivity)).trans
      (price_le_maximum P hb T)

theorem Mode.gates_scalar : @Mode.gates.scalar = @size := by
  funext n f
  exact optimalPrice_singleton f

theorem Mode.prices_scalar : @Mode.prices.scalar = @batchSize := rfl

theorem Mode.single (π : Mode) {f : BooleanFunction n} {S : Pool n}
    (h : f ∈ S) : π.scalar f ≤ π.cost S := π.mono (Set.singleton_subset_iff.mpr h)

theorem Mode.upper (π : Mode) (S : Pool n) (b : ℕ) (h : ∀ f ∈ S, π.scalar f ≤ b) :
    π.cost S ≤ S.ncard * b := by
  let v : S → BooleanFunction n := fun y => y.val
  have hh : Set.range v = S := by ext f;simp [v]
  have hu : Fintype.card S = S.ncard := by rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  cases π with
  | gates =>
    rw [congrFun gates_scalar n] at h
    change poolCost S ≤ _
    apply le_trans (b:=∑ i, size (v i))
    · simpa only [hh,size] using range_cost v
    simpa [hu] using sum_le_sum (s:=univ) (fun i _ => h (v i) i.property)
  | prices =>
    apply Nat.ceil_le.mpr
    have he : maximumPrice S ≤ ∑ i, maximumPrice {v i} := by
      simpa only [hh] using maximum_range v
    apply he.trans
    simpa [hu] using sum_le_sum (s:=univ) (fun i _ =>
      show maximumPrice {v i} ≤ (b:ℝ) from Nat.ceil_le.mp (h (v i) i.property))

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
