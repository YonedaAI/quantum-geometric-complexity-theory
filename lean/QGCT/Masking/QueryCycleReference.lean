module

public import QGCT.Masking.QueryCycleAverage

/-!
# A single small table with simultaneous parity bounds

For each nonempty set of at most d positions the unnormalized
translated parity has size at most 2√(2ⁿd(nd+1)). A union bound
using the (2nd+2)-th moment achieves this with one Boolean circuit.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.Moments
open scoped Classical

namespace Coherent.Oscillation

variable {n d k q : ℕ} {S : Finset (BitString n)} {K : Type*} [Field K]
  [Algebra (ZMod 2) K] [Fintype K] (b : BinaryBasis n K) (i : Fin n)

theorem enumerate (hs : S.Nonempty) (hd : #S ≤ d) :
    ∃ a : Fin d → BitString n, univ.image a = S := by
  obtain ⟨x,hx⟩ := hs
  let a (j : Fin d) := if h : j.val < #S then (S.equivFin.symm ⟨j,h⟩).val else x
  refine ⟨a,Subset.antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    unfold a
    split
    · exact Subtype.property _
    exact hx
  intro y hy
  let j := S.equivFin ⟨y,hy⟩
  refine mem_image.mpr ⟨Fin.castLE hd j,mem_univ _,?_⟩
  simp only [a,Fin.val_castLE,dite_eq_left j.isLt,Fin.eta,j,Equiv.symm_apply_apply]

theorem simultaneous (hd : 0 < d) (hk : n*d < k) (hq : 2*k*d ≤ q) :
    ∃ z : Fin q → K, ∀ S : Finset (BitString n), S.Nonempty → #S ≤ d →
      total S (table b i z)^2 ≤ 2 * ((2:ℝ)^n * d * (2*k)) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let W (a : Fin d → BitString n) := univ.image a
  let M := (2:ℝ)^n*d*(2*k)
  have he (a : Fin d → BitString n) : ∑ z : Fin q → K, total (W a) (table b i z)^(2*k) ≤
      M^k * Fintype.card (Fin q → K) := by
    have ha : #(W a) ≤ d := card_image_le.trans (by simp)
    apply (bound b i (S := W a) (univ_nonempty.image a) ((Nat.mul_le_mul_left _ ha).trans hq)).trans
    unfold M
    gcongr
  have hh : ∑ z : Fin q → K, ∑ a, total (W a) (table b i z)^(2*k) ≤
      ∑ _z : Fin q → K, (2*M)^k := by
    rw [sum_comm]
    apply (sum_le_sum fun a _ => he a).trans
    rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,rows,← pow_mul,nsmul_eq_mul,
      sum_const,card_univ,nsmul_eq_mul,mul_pow (2:ℝ) M,mul_comm (Fintype.card _ : ℝ),← mul_assoc]
    push_cast
    have hM : 0 ≤ M := by unfold M; positivity
    gcongr
    norm_num
  obtain ⟨z,_,hz⟩ := exists_le_of_sum_le univ_nonempty hh
  refine ⟨z,fun S hs ha => ?_⟩
  obtain ⟨a,rfl⟩ := enumerate hs ha
  apply le_of_pow_le_pow_left₀ (n := k) (by omega) (by positivity)
  rw [← pow_mul]
  exact (single_le_sum (f := fun a => total (W a) (table b i z)^(2*k))
    (fun _ _ => (even_two_mul k).pow_nonneg _) (mem_univ a)).trans hz

def mass (n d : ℕ) := 4 * (d+1) * (n*(d+1)+1)
def cost (n d : ℕ) := 2 + evalCost n (2*(n*(d+1)+1)*(d+1))

def Good (d : ℕ) (f : BooleanFunction n) :=
  ∀ S : Finset (BitString n), S.Nonempty → #S ≤ d → total S f ^ 2 ≤ 2^n*(mass n d : ℝ)

theorem reference (n d : ℕ) : ∃ f : BooleanFunction n, size f ≤ cost n d ∧ Good d f := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · refine ⟨fun _ => false,(Synthesis.const (s := inputs 0) false).complexity_le.trans
      (by unfold cost; omega),fun S _ _ => ?_⟩
    have hh : total S (fun _ => false) = 1 := by simp [total,parity,sign,BitString]
    rw [hh]
    have he : 1 ≤ mass 0 d := by unfold mass; simp; omega
    simpa using (Nat.cast_le (α := ℝ)).mpr he
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : Fintype (WordField n) := Fintype.ofEquiv _ (encode (wordBasis n))
  obtain ⟨z,hz⟩ := simultaneous (wordBasis n) ⟨0,hn⟩ (Nat.succ_pos d)
    (Nat.lt_succ_self _) le_rfl
  refine ⟨_,table_size (wordBasis n) ⟨0,hn⟩ z,fun S hs hd => ?_⟩
  apply (hz S hs (hd.trans (Nat.le_succ _))).trans
  unfold mass
  push_cast
  exact le_of_eq (by ring)

theorem poly {D : ℕ → ℕ} (h : PolynomiallyBounded D) :
    PolynomiallyBounded (fun n => cost n (D n)) ∧
      PolynomiallyBounded (fun n => mass n (D n)) := by
  unfold cost evalCost stepCost mass
  constructor <;> fun_prop

end Coherent.Oscillation

end QGCT.Masking
