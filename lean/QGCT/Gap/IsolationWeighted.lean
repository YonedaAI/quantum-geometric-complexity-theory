module

public import QGCT.Gap.IsolationPrune

/-!
# A uniform transfer for continuous gate weights

Assign a nonnegative binary price α and a nonnegative
negation price β ≤ α, with free constants. The weighted
optimum increases by 11mα to within β, simultaneously for
the entire interval of weights.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

variable {α β : ℝ}

def amount (α β : ℝ) (p : Program signature n k) :=
  α * (p.cost bcost:ℝ) + β * (p.cost notCost:ℝ)

def values (α β : ℝ) (f : Wire n) : Set ℝ :=
  {x | ∃ k, ∃ p : Program signature n k, f ∈ available interpretation p ∧ amount α β p = x}

def weighted (α β : ℝ) (f : Wire n) := sInf (values α β f)

theorem values_nonempty (α β : ℝ) (f : Wire n) : (values α β f).Nonempty := by
  obtain ⟨k,p,hp,_⟩ := optimum f
  exact ⟨_,k,p,hp,rfl⟩

theorem values_bounded (ha : 0 ≤ α) (hb : 0 ≤ β) (f : Wire n) :
    BddBelow (values α β f) := by
  refine ⟨0,?_⟩
  rintro _ ⟨_,p,_,rfl⟩
  unfold amount
  positivity

theorem weighted_le (ha : 0 ≤ α) (hb : 0 ≤ β) {p : Program signature n k}
    (hp : f ∈ available interpretation p) : weighted α β f ≤ amount α β p :=
  csInf_le (values_bounded ha hb _) ⟨_,p,hp,rfl⟩

theorem le_weighted {x : ℝ} (h : ∀ k, ∀ p : Program signature n k,
    f ∈ available interpretation p → x ≤ amount α β p) : x ≤ weighted α β f := by
  apply le_csInf (values_nonempty _ _ _)
  rintro _ ⟨_,p,hp,rfl⟩
  exact h _ p hp

theorem weighted_binary (f : Wire n) : weighted 1 0 f = binarySize f := by
  obtain ⟨k,p,hp,hc⟩ := optimum f
  refine le_antisymm ((weighted_le (α:=1) (β:=0) zero_le_one le_rfl hp).trans ?_) ?_
  · simp [amount,hc]
  apply le_weighted
  intro _ q hq
  simpa [amount] using (show (binarySize f:ℝ) ≤ (q.cost bcost:ℝ) by exact_mod_cast binary_le hq)

theorem weighted_ordinary (hf : ¬ Static f) : weighted 1 1 f = poolCost {f} := by
  obtain ⟨p,hp⟩ := poolCost_spec ({f} : Pool n)
  refine le_antisymm ((weighted_le (α:=1) (β:=1) zero_le_one zero_le_one
    (hp (Set.mem_singleton _))).trans ?_) ?_
  · simp [amount]
    exact_mod_cast p.cost_binaryCost_add_notCost.le.trans p.cost_nonconstantCost_le
  apply le_weighted
  intro k p hp
  obtain ⟨m,q,hq,hb,hn,hc⟩ := prune p
  have hu := poolCost_le q (Set.singleton_subset_iff.mpr (hq _ hp hf))
  have hh : poolCost {f} ≤ p.cost bcost + p.cost notCost := by omega
  simp [amount]
  exact_mod_cast hh

theorem weighted_upper (ha : 0 ≤ α) (hb : 0 ≤ β) (g : Wire r) (m : ℕ) :
    weighted α β (chain g m) ≤ weighted α β g + (11:ℝ)*m*α := by
  rw [← sub_le_iff_le_add]
  apply le_weighted
  intro k p hp
  obtain ⟨q,hq,hc,hn⟩ := lift_program m hp
  have hh := weighted_le ha hb hq
  unfold amount at hh ⊢
  rw [hc,hn] at hh
  push_cast at hh
  linarith only [hh]

theorem weighted_lower (hb : 0 ≤ β) (hle : β ≤ α) (hg : ¬ Static g) (m : ℕ) :
    weighted α β g + (11:ℝ)*m*α ≤ weighted α β (chain g m) + β := by
  rw [← sub_le_iff_le_add]
  apply le_weighted
  intro k p hp
  obtain ⟨j,q,hq,hc,hd⟩ := recover_counts hg hp
  have hh := weighted_le (hb.trans hle) hb hq
  have hc' : (q.cost bcost:ℝ) + 11*m ≤ p.cost bcost := by exact_mod_cast hc
  have hd' : (q.cost bcost:ℝ) + q.cost notCost + 11*m ≤
      (p.cost bcost:ℝ) + p.cost notCost + 1 := by exact_mod_cast hd
  unfold amount at hh ⊢
  linarith only [hh,mul_le_mul_of_nonneg_left hc' (sub_nonneg.mpr hle),
    mul_le_mul_of_nonneg_left hd' hb]

theorem weighted_transfer (hg : ¬ Static g) (m : ℕ) (hb : 0 ≤ β) (hle : β ≤ α) :
    weighted α β (chain g m) ∈ Set.Icc (weighted α β g + 11*m*α - β)
      (weighted α β g + 11*m*α) :=
  ⟨sub_le_iff_le_add.mpr (weighted_lower hb hle hg m),weighted_upper (hb.trans hle) hb _ _⟩

theorem weighted_rigid (ha : 0 ≤ α) (hb : 0 ≤ β) (hg : ¬ Static g)
    (he : poolCost {g} = binarySize g + minimumNot g) (m : ℕ) :
    weighted α β (chain g m) = α * (binarySize g + (11:ℝ)*m) + β*minimumNot g := by
  obtain ⟨p,hp⟩ := poolCost_spec ({chain g m} : Pool (r+7*m))
  have hh := hp (Set.mem_singleton _)
  obtain ⟨hc,hn,_⟩ := optimal_resources hg he hh le_rfl
  refine le_antisymm ((weighted_le ha hb hh).trans ?_) ?_
  · simp [amount,hc,hn]
  apply le_weighted
  intro k q hq
  have hc' := binary_le hq
  have ht' := lower_not hq
  rw [chain_exact hg] at hc'
  rw [chain_inversion] at ht'
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ ha) (mul_le_mul_of_nonneg_left ?_ hb)
  · exact_mod_cast hc'
  exact_mod_cast ht'

end QGCT.Gap.PairTests.Isolation
