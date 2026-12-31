module

public import QGCT.Gap.MaskProjection

/-!
# Preserving simultaneous savings in a balanced, hard completion

All masks and all independent seven-bit disjunctions share one
program recovery with the stated binary and length savings.
An arbitrary list of fewer than half as many tests as old rows,
up to a two-row margin, can be answered exactly as by parity.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Xor

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open BooleanSemantics

variable {f : Wire n} {U : Pool n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

theorem hard_recover (hf : ¬ Static f) {p : Program signature (n+7*m+r) k}
    (hp : hard f m r ∈ available interpretation p) :
    ∃ j, ∃ q : Program signature n j, f ∈ available interpretation q ∧
      j + 11*m + 3*r ≤ k ∧ q.cost bcost + 11*m + 3*r ≤ p.cost bcost := by
  obtain ⟨_,t,ht,_,ht',hb,_⟩ := recover (chain_nonstatic hf m) hp
  obtain ⟨j,q,hq,hj,hq'⟩ := chain_recover hf ht
  exact ⟨j,q,hq,by omega,by omega⟩

theorem hard_cost (hf : ¬ Static f) (m r : ℕ) :
    poolCost {f} + 11*m + 3*r ≤ poolCost {hard f m r} ∧
    poolCost {hard f m r} ≤ poolCost {f} + 11*m + 4*r ∧
    binarySize (hard f m r) = binarySize f + 11*m + 3*r := by
  have hh := ordinary (chain_nonstatic hf m) r
  rw [chain_pool hf] at hh
  exact ⟨hh.1,hh.2,by rw [hard,binary (chain_nonstatic hf m),chain_exact hf]⟩

theorem hard_gap (hf : ¬ Static f) (m r : ℕ) :
    maximumPrice {hard f m r} + (poolCost {f}:ℝ) + (m:ℝ)/2 ≤
      (poolCost {hard f m r}:ℝ) + maximumPrice {f} + r := by
  have hh : (poolCost {f}:ℝ) + 11*m + 3*r ≤ poolCost {hard f m r} := by
    exact_mod_cast (hard_cost hf m r).1
  have hp : maximumPrice {hard f m r} ≤ maximumPrice {chain f m} + 4*r :=
    price_upper (chain f m) r
  linarith only [hh,hp,chain_price f m]

theorem hard_savings (hf : ¬ Static f) (m r N : ℕ) :
    batchCost {hard f m r} N + N*poolCost {f} + m*(N/2) ≤
      N*poolCost {hard f m r} + batchCost {f} N + N*r := by
  have hh := Nat.mul_le_mul_left N (hard_cost hf m r).1
  have hp : batchCost {hard f m r} N ≤ batchCost {chain f m} N + N*(4*r) :=
    batch_upper (chain f m) r N
  have hc := chain_batch f m N
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc N 3,mul_comm N 3,Nat.mul_assoc] at hh
  rw [← Nat.mul_assoc N 4,mul_comm N 4,Nat.mul_assoc] at hp
  omega

structure Difficulty (n m r : ℕ) (f : Wire k) : Prop where
  size : threshold n + 11*m + 3*r < poolCost {f}
  price : (Balance.width (n+1):ℝ) ≤ 4 * (maximumPrice {f} + 1)
  gap : maximumPrice {f} + (m:ℝ)/2 ≤ (poolCost {f}:ℝ) + r
  savings : ∀ N, batchCost {f} N + m*(N/2) ≤ N*poolCost {f} + N*r

theorem difficult {g : Wire (n+1)} (hg : Costly n g) (m r : ℕ) :
    Difficulty n m r (hard g m r) := by
  constructor
  · have := hg.size
    have := (hard_cost hg.active m r).1
    omega
  · exact hg.price.trans (mul_le_mul_of_nonneg_left (lower_price g m r) (by norm_num))
  · linarith only [hard_gap hg.active m r,Voting.maximum_cost {g}]
  intro N
  have := hard_savings hg.active m r N
  have := batchCost_upper {g} N
  omega

def arity (n m d : ℕ) := n+1+7*m+(d+1)
def reference (n m d : ℕ) : Wire (arity n m d) := easy (n+1) m (d+1)

structure Witness (n m d : ℕ) (h : Wire (arity n m d)) : Prop
    extends Difficulty n m (d+1) h where
  balanced : IsBalancedTable h
  slices : ∀ S, S.card ≤ d → SameSlices S h (reference n m d)
  conditional : ∀ (S : Finset (Fin (arity n m d))) (a : ↥S → Bool),
    64^m * errorsOn S a h (reference n m d) ≤ 13^m * 2^S.card * amountOn S a
  exactBalance : ∀ (S : Finset (Fin (arity n m d))), S.card ≤ d → ∀ a : ↥S → Bool,
    #{x | BooleanSemantics.visible S x = a ∧ h x = false} =
      #{x | BooleanSemantics.visible S x = a ∧ h x = true}

theorem witness {g : Wire (n+1)} (hg : Costly n g) (m d : ℕ) :
    Witness n m d (hard g m (d+1)) :=
  ⟨difficult hg _ _,maskParity_balanced _ _,
    fun _ hs => maskParity_sameSlices _ _ (Nat.lt_succ_of_le hs),slice_bound g m (d+1),
    fun _ hs => maskParity_slice_balanced _ (Nat.lt_succ_of_le hs)⟩

theorem completion (hn : 9 ≤ n) (m d : ℕ) (T : Finset (BitString (arity n m d)))
    (ht : T.card+2 ≤ 2^n) :
    ∃ h, Witness n m d h ∧ ∀ x ∈ T, h x = reference n m d x := by
  let φ := projectOld (n+1) m (d+1)
  have hφ : (T.image φ).card + 2 ≤ 2^n := (Nat.add_le_add_right card_image_le _).trans ht
  obtain ⟨g,hg,ha⟩ := complete hn _ hφ (fun _ => true)
  exact ⟨_,witness hg m d,fun x hx => agrees (ha _ (mem_image_of_mem φ hx))⟩

theorem cheap (n m d : ℕ) :
    poolCost {reference n m d} ≤ 4*d+1 ∧ IsBalancedTable (reference n m d) :=
  ⟨easy_cost _ _ _,maskParity_balanced _ _⟩

end QGCT.Gap.PairTests.Isolation.Xor
