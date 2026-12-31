module

public import QGCT.Rates.Index

/-!
# Independent directions on interleaved channels

Each mode illuminates just one channel. Within a channel its direction
is a moment curve. Every fixed finite pattern of coordinates is
spanned on every tail of the interleaving.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter QGCT.Jets
open scoped Topology Classical

namespace QGCT.Rates


open Polynomial

variable {D : ℕ} {g : ℕ → ℝ}

def direction (D : ℕ) (g : ℕ → ℝ) (k r : ℕ) :=
  if rate D r = rate D k then g (offset D k) ^ offset D r else 0

theorem bounded (D : ℕ) (h : Ladder g) (k r : ℕ) : |direction D g k r| ≤ 1 := by
  unfold direction
  split
  · exact ordinary_unit h _ _
  simp

def channel (a : Fin (D+1)) (q : ℝ[X]) :=
  ∑ r ∈ q.support, if rate D r = a then monomial (offset D r) (q.coeff r) else 0

theorem evaluation (a : Fin (D+1)) (q : ℝ[X]) (k : ℕ) :
    eval (g k) (channel a q) = applyTo q (direction D g (index a k)) := by
  rw [channel,eval_finsetSum,applyTo,Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro r _
  by_cases he : rate D r = a <;> simp [direction,he]

theorem coeff_channel (q : ℝ[X]) (i : ℕ) (hi : i ∈ q.support) (D : ℕ) :
    (channel (rate D i) q).coeff (offset D i) = q.coeff i := by
  rw [channel,finsetSum_coeff,Finset.sum_eq_single_of_mem i hi]
  · simp
  intro j _ hj
  by_cases he : rate D j = rate D i
  · have ho : offset D j ≠ offset D i := fun he' => hj (by
      simpa only [unpack] using congrArg₂ index he he')
    simp [he,coeff_monomial,Ne.symm ho]
  simp [he]

theorem spanning (D : ℕ) (hg : Function.Injective g) : Rich (direction D g) := by
  intro q he
  have hz (a : Fin (D+1)) : channel a q = 0 := by
    obtain ⟨m,hm⟩ := eventually_atTop.1 ((index_limit a).eventually he)
    have hi : Function.Injective (fun n : ℕ => g (n+m)) :=
      fun _ _ h => Nat.add_right_cancel (hg h)
    apply eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨n,rfl⟩
    rw [Set.mem_ofPred_eq,IsRoot,evaluation]
    exact hm _ (Nat.le_add_left _ _)
  by_contra hn
  obtain ⟨i,hi⟩ := support_nonempty.mpr hn
  exact (mem_support_iff.mp hi) (by rw [← coeff_channel q i hi D,hz,coeff_zero])

end QGCT.Rates
