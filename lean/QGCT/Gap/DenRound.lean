module

public import QGCT.Gap.DenLoss

/-!
# A uniform upper bound for approximation at prescribed budgets

Floor each rescaled packing weight. The resulting submodular
price loses less than one unit per requested triple, so the
relative loss is at most the reciprocal of the budget.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Block

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m d b N a : ℕ} {F G : Family n} {H : Family m} {T : Triple n} {D : Pair n}

variable {w : Triple n → ℕ}

def rounded (b d : ℕ) (w : Triple n → ℕ) (T : Triple n) := b*w T/d

theorem rounded_capacity (h : Capacity F d w) (hd : 0 < d) :
    Capacity F b (rounded b d w) := by
  intro D
  apply Nat.le_of_mul_le_mul_right _ hd
  have hh := h D
  rw [pairLoad_eq] at hh
  rw [pairLoad_eq,sum_mul]
  refine le_trans ?_ (Nat.mul_le_mul_left b hh)
  rw [mul_sum]
  exact sum_le_sum fun T _ => Nat.div_mul_le_self _ _

theorem rounded_bound (hd : 0 < d) (b : ℕ) (w : Triple n → ℕ) (F : Family n) :
    b*(∑ T ∈ F, w T) ≤ d*((∑ T ∈ F, rounded b d w T)+F.card) := by
  have h (T : Triple n) : b*w T ≤ d*(rounded b d w T+1) := by
    have hh := Nat.mod_lt (b*w T) hd
    have he := Nat.div_add_mod (b*w T) d
    rw [rounded,mul_add,mul_one]
    omega
  have hs := sum_le_sum (s := F) fun t _ => h t
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at hs
  exact hs

theorem rescale (F : Family n) (b : ℕ) (hd : 0 < d) (p : SubmodPrice n d) :
    ∃ q : SubmodPrice n b,
      b*p.value (outputs F) ≤ d*(q.value (outputs F)+F.card) := by
  obtain ⟨w,h,hp⟩ := integral_packing_of_price p F
  have hq := rounded_capacity (b := b) h hd
  refine ⟨hq.price,(Nat.mul_le_mul_left _ hp).trans ?_⟩
  rw [hq.price_value,Nat.mul_add]
  exact (Nat.add_le_add_left (rounded_bound hd b w F) _).trans_eq (by ring)

theorem approximate (F : Family n) (b : ℕ) :
    ∃ q : SubmodPrice n b,
      b*maximumPrice (outputs F) ≤ (q.value (outputs F):ℝ)+F.card := by
  obtain ⟨d,hd,p,hp⟩ := maximumPrice_attained (outputs F)
  obtain ⟨q,hq⟩ := rescale F b hd p
  refine ⟨q,?_⟩
  rw [← hp,← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr hd),mul_comm _ (d:ℝ)]
  exact_mod_cast hq

theorem baseline (F : Family n) : (F.card:ℝ) ≤ maximumPrice (outputs F) := by
  have h : Capacity F 1 (fun _ => 0) := by intro D; simp [pairLoad]
  simpa [h.price_value] using price_le_maximum h.price Nat.one_pos (outputs F)

theorem relative (F : Family n) (b : ℕ) :
    ∃ q : SubmodPrice n b,
      b*maximumPrice (outputs F) ≤ (q.value (outputs F):ℝ)+maximumPrice (outputs F) := by
  obtain ⟨q,hq⟩ := approximate F b
  exact ⟨q,hq.trans (add_le_add le_rfl (baseline F))⟩

end QGCT.Gap.Cover.Block
