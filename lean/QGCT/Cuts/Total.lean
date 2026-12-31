module

public import QGCT.Cuts.Geometric

/-!
# Telescoping all subset sizes with an exact quartic remainder
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

def tail (i : ℕ) : ℝ :=
  (2*(i:ℝ)^4 + 16*i^3 + 72*i^2 + 208*i + 300) / 2^i

theorem difference (i : ℕ) : term i = tail i - tail (i+1) := by
  unfold term tail
  rw [pow_succ (2:ℝ)]
  push_cast
  field_simp
  ring

theorem sum_term (k : ℕ) : ∑ i ∈ range k, term i ≤ 300 := by
  simp only [difference,sum_range_sub']
  have hh : 0 ≤ tail k := by unfold tail; positivity
  have he : tail 0 = 300 := by norm_num [tail]
  linarith

variable {I : Type*} [Fintype I] {C : ℝ}

theorem across (hC : Gain C) (p : Model n I) (R : I → Finset (BitString n))
    (hr : ∀ j, (p.row j).points ⊆ R j) (hk : ∀ j, (R j).card = k) :
    (k:ℝ)^2 * (price p R k - price p R 0) ≤ 2163600*C*4^k := by
  have hh := sum_le_sum (s := range k) fun i hi =>
    sum_stage hC (mem_range.mp hi) rfl (stage hC p R hr hk (mem_range.mp hi) rfl)
  rw [← mul_sum,sum_range_sub,← mul_sum] at hh
  have hc := hC.pos
  linarith only [hh,mul_le_mul_of_nonneg_left (sum_term k)
    (by positivity : (0:ℝ) ≤ 7212*C*4^k)]

theorem top (p : Model n I) (R : I → Finset (BitString n))
    (hr : ∀ j, (p.row j).points ⊆ R j) (hk : ∀ j, (R j).card = k) :
    price p R k = (p.fee univ).value Set.univ := by
  unfold price Model.fee
  apply sum_congr rfl
  intro j _
  rw [level,← hk j,layer_self,account,full (p.row j) (hr j)]

theorem bottom (p : Model n I) (R : I → Finset (BitString n)) :
    price p R 0 ≤ (p.fee univ).value (inputs n) + 1 := by
  have he : ground (∅ : Finset (BitString n)) ⊆ insert (fun _ => false) (inputs n) := by
    rintro f (hf|⟨B,hb,rfl⟩)
    · exact Set.mem_insert_of_mem _ hf
    apply Set.mem_insert_iff.mpr
    left
    have h : B = ∅ := Subset.antisymm hb (empty_subset _)
    funext y
    simp [h,flag]
  simp only [price,level,layer_zero,account]
  exact ((p.fee univ).mono he).trans
    ((p.fee univ).step _ (.const false) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j))

end QGCT.Cuts
