module

public import QGCT.Boundary.Duality

/-!
# A size bound for families of Boolean gate cuts
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Boundary

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Coverage

variable {n : ℕ} {ι : Type*}

/-- Units in the weighted coverage estimate. -/
def scale (n : ℕ) := 40 + 2816*n

theorem positive (n : ℕ) : 0 < scale n := by unfold scale; omega

variable {A : ι → Pool n} {I : Finset ι} {f : Fn n} {s : ℕ}

def left (A : ι → Pool n) (I : Finset ι) (r : Rule n) : Finset ι :=
  I.filter (fun i => ¬ Hits r (A i))

lemma after_rule (h : Lower A I s) (r : Rule n) :
    Lower A (left A I r) (s - 1) := by
  intro Γ hΓ
  have p : s ≤ (insert r Γ).card := by
    apply h
    intro i hi
    by_cases hr : Hits r (A i)
    · exact ⟨r, mem_insert_self _ _, hr⟩
    obtain ⟨e,he,hh⟩ := hΓ i (mem_filter.mpr ⟨hi,hr⟩)
    exact ⟨e, mem_insert_of_mem he, hh⟩
  have := card_insert_le r Γ
  omega

/-- No family is sparse in the incidence matrix of all gate rules.
This holds on every nonempty set of columns, including repetitions. -/
theorem density [Fintype ι] (hc : ∀ i, Cut {f} (A i)) (hI : 0 < I.card) :
    ∃ r : Rule n, I.card ≤ scale n * (I.filter (fun i => Hits r (A i))).card := by
  by_contra! h
  let w : Weights ι := ⟨fun i => ind (i ∈ I), fun _ => ind_nonneg _⟩
  have total (p : ι → Prop) :
      w.total (fun i => ind (p i)) = ((I.filter p).card : ℝ) := by
    simp only [Weights.total, w, ind, ite_mul, zero_mul, one_mul, ← sum_filter,
      filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have pos : (0 : ℝ) < scale n := by exact_mod_cast positive n
  have L : Legal w A (((I.card - 1 : ℕ) : ℝ) / scale n) := by
    refine ⟨?_, ?_, ?_⟩
    · exact div_nonneg (Nat.cast_nonneg _) pos.le
    · exact fun i j => (hc i).1 ⟨j,rfl⟩
    · intro o v
      let r : Rule n := ⟨o,v⟩
      change w.total (fun i => ind (Hits r (A i))) ≤ _
      rw [total, le_div_iff₀ pos, mul_comm]
      have hh := h r
      exact_mod_cast Nat.le_sub_one_of_lt hh
  have eq : w.total (fun i => miss (A i) f) = I.card := by
    unfold miss
    rw [total]
    have hall (i : ι) : f ∉ A i := fun hf => (hc i).2 (Set.singleton_subset_iff.mpr hf)
    simp [hall]
  have step := L.ceiling f
  have es : (40 + 2816*(n:ℝ)) = scale n := by simp [scale]
  rw [eq, es, mul_div_cancel₀ _ pos.ne'] at step
  have small : I.card ≤ I.card - 1 := by exact_mod_cast step
  omega

theorem shrink [Fintype ι] (hc : ∀ i, Cut {f} (A i)) (hI : 0 < I.card) :
    ∃ r : Rule n, scale n * (left A I r).card ≤ (scale n - 1) * I.card := by
  obtain ⟨r,hr⟩ := density hc hI
  refine ⟨r, ?_⟩
  have he : (I.filter (fun i => Hits r (A i))).card + (left A I r).card = I.card :=
    card_filter_add_card_filter_not _
  have hh := congrArg (scale n * ·) he
  rw [mul_add] at hh
  rw [Nat.sub_mul, one_mul]
  omega
end QGCT.Boundary
