module

public import QGCT.Gap.PeriodModel

/-!
# A small enough primal-dual gap guarantees an optimal refinement

Both sides can be improved independently with determinant
denominators whose product is bounded by B. A gap below 1/B
therefore forces equality after the two refinements.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

open Submodule

variable {A : ι → κ → ℝ} {d : ι → ℝ} {x : κ → ℝ}

variable {y : ι → ℝ}

variable {B m N : ℕ}

theorem isolated {k l : ℕ} {a b : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hu : k^2 ≤ B) (hv : l^2 ≤ B) (ha : Cleared k a) (hb : Cleared l b)
    (he : b ≤ a) (ht : B*(a-b) < 1) : a = b := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  have hc : k*l ≤ B := by
    rcases le_total k l with h|h
    · exact (Nat.mul_le_mul_right _ h).trans (by simpa [pow_two] using hv)
    exact (Nat.mul_le_mul_left _ h).trans (by simpa [pow_two] using hu)
  have hr : ((p*l:ℕ):ℝ) - (q*k:ℕ) = ((k*l:ℕ):ℝ)*(a-b) := by
    push_cast
    rw [hp,hq]
    ring
  have hx := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sub_nonneg.mpr he)).trans_lt ht
  rw [← hr] at hx
  have hi : p*l < q*k+1 := by exact_mod_cast (show ((p*l:ℕ):ℝ) < (q*k:ℕ)+1 by linarith)
  have hy : ((p*l:ℕ):ℝ) ≤ (q*k:ℕ) := Nat.cast_le.mpr (Nat.le_of_lt_succ hi)
  have hz : (a-b) ≤ 0 := nonpos_of_mul_nonpos_right
    (hr.symm.trans_le (sub_nonpos.mpr hy)) (by positivity)
  exact le_antisymm (sub_nonpos.mp hz) he

structure Contest (A : ι → κ → ℝ) (d : ι → ℝ) (x : κ → ℝ) (y : ι → ℝ) : Prop where
  feasible : Feasible A d x
  pos : ∀ i, 0 ≤ y i
  total : mix A y = 1

def gap (d : ι → ℝ) (x : κ → ℝ) (y : ι → ℝ) := 1 ⬝ᵥ x - y ⬝ᵥ d

def profile (A : ι → κ → ℝ) (d : ι → ℝ) (x : κ → ℝ) (y : ι → ℝ) : ι ⊕ ι → ℝ :=
  Sum.elim (slack A d x) y

def closed (A : ι → κ → ℝ) (d : ι → ℝ) (m : ℕ) (z : κ → ℝ) (w : ι → ℝ) :=
  Pairing A d 1 z w ∧ (∀ j, Cleared m (z j)) ∧ ∀ i, Cleared m (w i)

theorem Contest.amount (h : Contest A d x y) : 0 ≤ gap d x y := by
  rw [gap,← h.total,← dual_gap]
  exact sum_nonneg fun i _ => mul_nonneg (h.pos i) (h.feasible i)

theorem Contest.nonneg (h : Contest A d x y) (i) : 0 ≤ profile A d x y i := by
  rcases i with i | i
  · exact h.feasible i
  exact h.pos i

theorem Model.near (M : Model A d B) (h : Contest A d x y)
    (hs : B * gap d x y < 1) :
    ∃ z w, Pairing A d 1 z w ∧ tight A d x ⊆ tight A d z ∧ live w ⊆ live y := by
  obtain ⟨z,hz,he,hsub,k,hk,hu,hp⟩ := M.primal h.feasible
  obtain ⟨w,hw,hm,hf,hsu,l,hl,hv,hq⟩ := M.dual h.pos h.total
  have hh : Contest A d z w := ⟨hz,hw,hm⟩
  have ht : gap d z w ≤ gap d x y := sub_le_sub he hf
  have ha := isolated hk hl hu hv hp hq (sub_nonneg.mp hh.amount)
    ((mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg B)).trans_lt hs)
  exact ⟨z,w,paired hz hw hm ha,hsub,hsu⟩

theorem Model.refinement (M : Model A d B) (h : Contest A d x y)
    (hs : B * gap d x y < 1) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Nat.sqrt B ∧ ∃ z w, closed A d m z w ∧
      ∀ i, profile A d x y i = 0 → profile A d z w i = 0 := by
  obtain ⟨u,v,hc,ha,hb⟩ := M.near h hs
  obtain ⟨m,hm,ht,z,w,hz,hq,hw,h₁,h₂⟩ := hc.scale M.toStandard.separates
    M.entries M.integral_rhs (fun _ => ⟨1,by simp⟩) M.feasible_pos B M.det_bound
  refine ⟨m,hm,Nat.le_sqrt'.mpr ht,z,w,⟨hz,hq,hw⟩,?_⟩
  rintro (i|i) hi
  · exact (mem_tight i).mp (h₁ (ha ((mem_tight i).mpr hi)))
  exact not_ne_iff.mp fun hn => ((mem_live i).mp (hb (h₂ ((mem_live i).mpr hn)))) hi

end QGCT.Gap.Cover.Determinants
