module

public import QGCT.Circle.Arithmetic
public import QGCT.Marked.Valued

/-!
# The squarefree annihilator and symmetric time windows

Repeated eigenvalues are counted just once. Every consecutive window
that fits into the time range gives one equation on the same coefficients.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


open QGCT.Marked
variable {W : Type*} [Fintype W] [DecidableEq W] {q n L : ℕ} {U : Matrix W W ℂ}
  {v : W → ℂ} {m : ℕ → ℝ}

def Window (z : Fin n → ℂ) (m : ℕ → ℝ) (L : ℕ) :=
  ∀ t, t ≤ L → n ≤ t+L →
    ∑ j ∈ range (n+1), (nodes z).coeff j * (m (t-j+(j-t)) : ℂ) = 0

theorem window (hv : Matches U v m L) (hq : 0 < q) (hu : U ^ q = 1) :
    ∃ n, 0 < n ∧ n ≤ Fintype.card W ∧ ∃ z : Fin n → ℂ, Function.Injective z ∧
      (∀ i, z i ^ q = 1) ∧ Window z m L := by
  obtain ⟨b,e,he,hb⟩ := Periodic.modes hq.ne' hu
  have hW : Nonempty W := by
    by_contra! h
    have hh := hv.normalized
    simp [dotProduct] at hh
  let S := Set.range e
  let n := Fintype.card S
  let φ := (Fintype.equivFin S).symm
  let z : Fin n → ℂ := fun i => (φ i).val
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨Set.rangeFactorization e hW.some⟩
  have hle : n ≤ Fintype.card W :=
    Fintype.card_le_of_surjective (Set.rangeFactorization e) Set.rangeFactorization_surjective
  have zi : Function.Injective z := Subtype.val_injective.comp φ.injective
  refine ⟨n,hn,hle,z,zi,fun i => ?_,?_⟩
  · obtain ⟨j,hj⟩ := (φ i).property
    change (φ i).val ^ q = 1
    rw [← hj,he]
  have hz (i : W) : (∑ j ∈ range (n+1), (nodes z).coeff j * e i ^ j) = 0 := by
    obtain ⟨k,hk⟩ := φ.surjective (Set.rangeFactorization e i)
    have hk' : z k = e i := congrArg Subtype.val hk
    rw [← Polynomial.eval_eq_sum_range' (by rw [degree_nodes]; omega),← hk',vanishes]
  intro t ht hl
  let u := U ^ t *ᵥ v
  have hw (j : ℕ) (hj : j ∈ range (n+1)) :
      (m (t-j+(j-t)) : ℂ) = ∑ i, e i ^ j * (b.repr v i * (star u ⬝ᵥ b i)) := by
    have := mem_range.mp hj
    have heq : U ^ j *ᵥ v = ∑ i, b.repr v i • (e i ^ j • b i) := by
      calc
        _ = (U ^ j).mulVecLin (∑ i, b.repr v i • b i) := by rw [b.sum_repr,mulVecLin_apply]
        _ = _ := by
          rw [mulVecLin_pow,map_sum]
          exact sum_congr rfl fun i _ => by rw [map_smul,(hb i).pow_apply]
    rw [← hv.symmetric (by omega : t-j+(j-t) ≤ L),heq,dotProduct_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    unfold u
    ring
  calc
    _ = ∑ j ∈ range (n+1), ∑ i, (nodes z).coeff j * e i ^ j *
        (b.repr v i * (star u ⬝ᵥ b i)) := by
      refine sum_congr rfl fun j hj => ?_
      rw [hw j hj,mul_sum]
      exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    _ = 0 := by
      rw [sum_comm]
      exact sum_eq_zero fun i _ => by rw [← sum_mul,hz,zero_mul]

end QGCT.Circle
