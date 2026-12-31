module

public import QGCT.Gap.SparseTable

/-!
# Soundness of a sparse Boolean circuit lower bound

All certificate inequalities use natural numbers. Any domain
works. With parameter k = 2 b the residual fractional loss is
strictly less than a single ordinary gate.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Sparse

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

open Round (budget level)
open Balance (paid Tables mem_paid)
open Zone (Label)

variable {D : Set (Pool n)} {w : D → Label b k}

def Reaches (w : D → Label b k) (S : Pool n) :=
  k * level b k ≤ (k+1)*evaluate w S

theorem price_fraction (hb : 0 < b) (hk : 0 < k) (h : Valid w) (ht : Reaches w T) :
    ((k:ℝ)/(k+1))^2 * b ≤ maximumPrice T := by
  apply le_trans _ (price_le_maximum h.price (Round.positive hb hk) T)
  have hh : (k:ℝ)*level b k ≤ ((k:ℝ)+1)*evaluate w T := by exact_mod_cast ht
  rw [pow_two,mul_assoc,← Zone.level_ratio hb hk]
  change _ ≤ (evaluate w T:ℝ)/budget b k
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [div_le_iff₀ (by positivity),mul_comm (evaluate w T:ℝ)]
  exact hh

theorem cost {w : D → Label b (2*b)} (hb : 0 < b) (h : Valid w) (ht : Reaches w T) :
    b ≤ poolCost T := by
  by_contra! hl
  have hu := (price_fraction hb (by positivity) h ht).trans (Zone.maximum_le_cost T)
  push_cast at hu
  have hv : (poolCost T:ℝ)+1 ≤ b := by exact_mod_cast hl
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hu
  have hm := mul_le_mul_of_nonneg_right hv (sq_nonneg ((2:ℝ)*b+1))
  linarith only [hu,hm,Nat.cast_nonneg b (α:=ℝ)]

theorem circuit {w : D → Label b (2*b)} (hb : 0 < b) (h : Valid w)
    (ht : Reaches w {f}) : b ≤ complexity interpretation (single f) := by
  simpa only [show poolCost {f} = _ from optimalPrice_singleton f] using cost hb h ht

theorem input_eq {c : ℕ} (P : SubmodPrice n c) (S : Pool n) :
    P.value (S ∪ inputs n) = P.value S := by
  have hh := P.submod S (inputs n)
  rw [P.free] at hh
  exact le_antisymm (by omega) (P.mono Set.subset_union_left)

theorem erase_eq {c : ℕ} (P : SubmodPrice n c) (S : Pool n) :
    P.value (erase S) = P.value S :=
  le_antisymm (P.mono (erase_subset S)) ((P.mono (erase_cover S)).trans (input_eq P _).le)

theorem represent (P : SubmodPrice n (budget b k)) (h : ∀ S, evaluate w S = P.value S) :
    Valid w where
  free := by
    rw [h]
    exact Nat.eq_zero_of_le_zero ((P.mono (Set.empty_subset _)).trans P.free.le)
  monotone _ _ _ he := by rw [h,h]; exact P.mono he
  square S _ T _ := by simp only [h]; exact P.submod S T
  gate S _ o v hv := by
    rw [h,h]
    have he := P.step (S ∪ inputs n) o v hv
    rw [input_eq,← Set.insert_union,input_eq] at he
    exact he

theorem encode (P : SubmodPrice n (budget b k)) (hc : ∀ S, P.value S ≤ level b k)
    (he : ∀ S, erase S ∉ D → P.value S = level b k) :
    ∃ w : D → Label b k, Valid w ∧ ∀ S, evaluate w S = P.value S := by
  let w : D → Label b k := fun S => ⟨P.value S.val,Nat.lt_succ_of_le (hc S.val)⟩
  have hh (S : Pool n) : evaluate w S = P.value S := by
    by_cases hs : erase S ∈ D
    · rw [evaluate,dite_eq_left hs]
      exact erase_eq P S
    rw [outside hs,he S hs]
  exact ⟨w,represent P hh,hh⟩

end QGCT.Gap.Library.Sparse
