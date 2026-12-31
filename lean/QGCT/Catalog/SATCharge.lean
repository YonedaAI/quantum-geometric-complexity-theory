module

public import QGCT.Catalog.SATBias

/-!
# Charging correlation at a fixed input cut

For a positive threshold j, fewer than 2^j distinct labels are
needed for crossing records costing less than j bits, including
the verdict. The signed bias on these short records is exponentially
small in the remaining address length.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Parity

open Matrix

variable {q : ℕ}

variable {g : Point d → Bool} (H : Panel M p q g T S) {j a : ℕ}

def Panel.charge (r : Mark p q) (z : Point d) :=
  costBits k Q T S * (H.stamp r z).2.length

def Panel.short (r : Mark p q) (j : ℕ) :=
  univ.filter (fun z => H.charge r z < j)

theorem Panel.short_closed (r : Mark p q) (j : ℕ) :
    H.closed r (H.short r j) := by
  intro z hz y he
  exact mem_filter.mpr ⟨mem_univ _,by rw [charge,he]; exact (mem_filter.mp hz).2⟩

theorem stamp_bound {A : Finset (Bool × List α)} [Fintype α]
    (hb : Fintype.card α < 2^b) (hp : 0 < b) (hj : 0 < j)
    (he : ∀ l ∈ A, b * l.2.length < j) : A.card ≤ 2^j := by
  let f (l : Bool × List α) : BitString 1 := fun _ => l.1
  have hi : Function.Injective (fun l : Bool × List α => (f l,l.2)) := by
    intro x y h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext (congrFun h₁ 0) h₂
  have hu := short_count (S := A) (u := f) (w := Prod.snd)
    hb hp hi.injOn (j-1)
  rw [filter_true_of_mem (fun l hl => Nat.le_sub_one_of_lt (he l hl)),
    ← pow_add,Nat.add_sub_of_le hj] at hu
  exact hu

variable [Finite Q]

theorem Panel.short_card (r : Mark p q) (hj : 0 < j) :
    ((H.short r j).image (H.stamp r)).card ≤ 2^j := by
  let _ := Fintype.ofFinite Q
  have hb : 0 < costBits k Q T S := by
    have hs : 0 < Nat.size (3*(Nat.card Q+1)) := Nat.size_pos.mpr (by omega)
    unfold costBits snapshotBitBudget
    omega
  refine stamp_bound (card_canonicalSnapshot_lt_two_pow _ _ _) hb hj ?_
  intro l hl
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
  exact (mem_filter.mp hx).2

theorem Panel.short_bias (r : Mark p q) (hj : 0 < j) (ha : j + 2*a ≤ d) :
    (∑ z ∈ H.short r j, score g z) ≤ population d / 2^a := by
  have hs := H.bias_bound r (H.short_closed r j)
  have hu : ((H.short r j).image (H.stamp r)).card ≤ 2^j := H.short_card _ hj
  have hc : ((H.short r j).card : ℝ) ≤ population d :=
    Nat.cast_le.mpr (card_le_univ _)
  have hn := population_pos d
  apply le_of_sq_le_sq _ (by positivity)
  refine hs.trans ?_
  have ht : (((H.short r j).image (H.stamp r)).card : ℝ) ≤ 2^j := by exact_mod_cast hu
  refine (mul_le_mul ht (mul_le_mul_of_nonneg_right hc (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [div_pow,le_div_iff₀ (by positivity)]
  calc
    _ = 2^(j+2*a)*(population d * 2^d) := by
      rw [pow_add,mul_comm 2 a,pow_mul]; ring
    _ ≤ 2^d * (population d * 2^d) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ha) (by positivity)
    _ = _ := by rw [population_eq]; ring

theorem Panel.pressure (r : Mark p q) (hj : 0 < j) (ha : j + 2*a ≤ d) :
    (j : ℝ) * (total g - population d / 2^a) ≤ ∑ z, (H.charge r z : ℝ) := by
  let A := H.short r j
  let B := univ.filter (fun z => ¬ H.charge r z < j)
  have he : (∑ z ∈ A, score g z) + ∑ z ∈ B, score g z = total g :=
    sum_filter_add_sum_filter_not _ _ _
  have hu : total g - population d / 2^a ≤ ∑ z ∈ B, score g z := by
    rw [← he]
    exact sub_le_iff_le_add.mpr ((add_comm _ _).le.trans
      (add_le_add_right (H.short_bias r hj ha) _))
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (g := fun z => (H.charge r z : ℝ)) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))
  intro z hz
  have hz' : j ≤ H.charge r z := not_lt.mp (mem_filter.mp hz).2
  exact (mul_le_of_le_one_right (by positivity) (score_le _ _)).trans (Nat.cast_le.mpr hz')

end Parity

end QGCT.Catalog.Split
