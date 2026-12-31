module

public import QGCT.Circle.Filter

/-!
# Turning an isolation filter into a corrected polynomial prefix
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


open Polynomial
variable {n d s L : ℕ} {a : ℂ} {z : Fin n → ℂ} {u : ℕ → ℂ} {m : ℕ → ℝ} {f : Fin d → ℂ}

def offsets (f : Fin d → ℂ) (u : ℕ → ℂ) (j : Fin (d-1)) :=
  -applyWindow f u 0 j.val

theorem change_range (g : ℕ → ℂ) {s t : ℕ} (hs : ∀ j, s ≤ j → g j = 0)
    (ht : ∀ j, t ≤ j → g j = 0) : ∑ j ∈ range s, g j = ∑ j ∈ range t, g j := by
  rcases le_total s t with h|h
  · exact sum_subset (range_mono h) fun j _ hj => hs j (le_of_not_gt (mt mem_range.mpr hj))
  · exact (sum_subset (range_mono h) fun j _ hj => ht j (le_of_not_gt (mt mem_range.mpr hj))).symm

theorem early (z : Fin n → ℂ) (s : ℕ) (ha : a ≠ 0) :
    a^s * prefixValue z s a⁻¹ = ∑ j ∈ range s, (nodes z).coeff j * a^(s-j) := by
  let g := fun j => if j < s then (nodes z).coeff j * (a⁻¹)^j else 0
  have he := change_range g (s := n+1) (t := s) (by
    intro j hj
    have hz : (nodes z).coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by rw [degree_nodes]; omega)
    simp [g,hz]) (fun j hj => by simp [g,not_lt.mpr hj])
  rw [show prefixValue z s a⁻¹ = ∑ j ∈ range s, g j from he,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  unfold g
  rw [ite_eq_left (mem_range.mp hj),inv_pow,pow_sub₀ _ ha (mem_range.mp hj).le]
  ring

theorem Window.weighted (hw : Window z m L) (h : ∀ j, j ≤ L → (m j : ℂ) = u j)
    (hs : s+(d-1) ≤ L) (hn : n ≤ s+L) (f : Fin d → ℂ) :
    ∑ j ∈ range (n+1), (nodes z).coeff j * applyWindow f u s j = 0 := by
  unfold applyWindow
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  have he := hw (s+k.val) (by omega) (by omega)
  apply Eq.trans _ (show (∑ j ∈ range (n+1), (nodes z).coeff j *
    (m (s+k.val-j+(j-(s+k.val))) : ℂ)) * f k = 0 by rw [he,zero_mul])
  rw [sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [h _ (by omega),mul_assoc]

theorem Window.corrected (hw : Window z m L) (h : ∀ j, j ≤ L → (m j : ℂ) = u j)
    (hs : s+(d-1) ≤ L) (hn : n ≤ s+L) (hf : Isolates f u a) (ha : a ≠ 0) :
    Corrected z s a (offsets f u) := by
  let g := fun j => (nodes z).coeff j * applyWindow f u s j
  have he : ∑ j ∈ range (s+(d-1)), g j = 0 := by
    apply Eq.trans _ (hw.weighted h hs hn f)
    refine change_range g (fun j hj => by simp [g,hf.right s j hj]) fun j hj => ?_
    unfold g
    rw [coeff_eq_zero_of_natDegree_lt (by rw [degree_nodes]; omega),zero_mul]
  rw [sum_range_add] at he
  unfold Corrected
  rw [early z s ha]
  calc
    _ = ∑ j ∈ range s, g j :=
      sum_congr rfl fun j hj => by unfold g; rw [hf.left s j (mem_range.mp hj).le]
    _ = -(∑ j ∈ range (d-1), g (s+j)) := eq_neg_of_add_eq_zero_left he
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => g (s+j)),← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by simp only [g,middle_window,offsets,mul_neg]

end QGCT.Circle
