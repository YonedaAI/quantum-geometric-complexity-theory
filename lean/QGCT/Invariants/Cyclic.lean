module

public import QGCT.Invariants.Joint
public import QGCT.Marked.Gram
public import QGCT.Marked.Reflection

/-!
# A cyclic normal form for pairs

In the basis of iterates of the vector, the clock is a shift.
The entire list of moments is in row zero of the second matrix.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Matrix Finset MvPolynomial

namespace QGCT.Invariants

open QGCT.Marked

variable {W : Type*} {n : ℕ} [NeZero n] (e : W ≃ Fin n)

def next (j : W) := e.symm ⟨((e j).val + 1) % n, Nat.mod_lt _ (NeZero.pos _)⟩

def shift : Operator W := .of fun i j => if i = next e j then 1 else 0

variable [DecidableEq W]

def reset (m : ℕ → ℂ) : Operator W := .of fun i j =>
  (if i = j then 1 else 0) - (if i = e.symm 0 then m (e j).val else 0)
    - (if i = e.symm 0 then m (e j).val else 0)

variable [Fintype W] {U : Operator W} {v : W → ℂ}

def listValues (U : Operator W) (v : W → ℂ) (j : ℕ) := value v (U ^ j)

def Cyclic (U : Operator W) (v : W → ℂ) (n : ℕ) :=
  U ^ n = 1 ∧ (orbit U v n).rank = n

def basis (U : Operator W) (v : W → ℂ) : Operator W :=
  reindex (Equiv.refl W) e.symm (orbit U v n)

omit [NeZero n] in
theorem column (U : Operator W) (v : W → ℂ) (j : W) :
    (basis e U v).col j = (U ^ (e j).val) *ᵥ v := rfl

omit [NeZero n] in
theorem basis_unit (h : Cyclic U v n) : IsUnit (basis e U v) := by
  rw [← mulVec_surjective_iff_isUnit,mulVec_surjective_iff_rank_eq_card,basis,rank_reindex,
    h.2,Fintype.card_congr e,Fintype.card_fin]

theorem advance (h : Cyclic U v n) (j : W) :
    U *ᵥ (basis e U v).col j = (basis e U v).col (next e j) := by
  rw [column,column,mulVec_mulVec,← pow_succ',next,Equiv.apply_symm_apply]
  by_cases hj : (e j).val + 1 < n
  · simp [Nat.mod_eq_of_lt hj]
  have he : (e j).val + 1 = n := by omega
  simp [he,h.1]

theorem move (h : Cyclic U v n) :
    U * basis e U v = basis e U v * shift e := by
  ext i j
  change (U *ᵥ (basis e U v).col j) i = _
  rw [advance e h,Matrix.mul_apply,sum_eq_single_of_mem (next e j) (mem_univ _)]
  · simp [shift]
  intro k _ hk
  simp [shift,hk]

theorem evaluate (U : Operator W) (v : W → ℂ) :
    reflection v * basis e U v = basis e U v * reset e (listValues U v) := by
  have hv (i : W) : basis e U v i (e.symm 0) = v i := by
    change (basis e U v).col (e.symm 0) i = _
    rw [column,Equiv.apply_symm_apply,Fin.val_zero,pow_zero,one_mulVec]
  have he (j : W) : (star v ᵥ* basis e U v) j = listValues U v (e j).val := by
    change star v ⬝ᵥ (basis e U v).col j = _
    rw [column]
    rfl
  rw [reflection,pin,sub_mul,sub_mul,one_mul,vecMulVec_mul]
  ext i j
  simp only [Matrix.sub_apply,vecMulVec_apply,he,Matrix.mul_apply,reset,of_apply,mul_sub,
    sum_sub_distrib,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,ite_true,hv]

theorem model (h : Cyclic U v n) :
    ∃ G : GL W ℂ, change G U = shift e ∧
      change G (reflection v) = reset e (listValues U v) := by
  obtain ⟨G,hG⟩ := basis_unit e h
  have hm := move e h
  have he := evaluate e U v
  rw [← hG] at hm he
  refine ⟨G⁻¹,?_,?_⟩
  · rw [change,inv_inv,Matrix.mul_assoc,hm,← Matrix.mul_assoc,Units.inv_mul,one_mul]
  rw [change,inv_inv,Matrix.mul_assoc,he,← Matrix.mul_assoc,Units.inv_mul,one_mul]

end QGCT.Invariants
