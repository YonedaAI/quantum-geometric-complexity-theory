module

public import QGCT.Masking.QueryWords

/-!
# Parallel branches of a common oracle word

An extra finite register can control the fixed unitaries. The oracle
acts identically on every branch, so a shared word incurs its original
query count independently of the number of branches.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent

variable {n : ℕ} {Z J : Type*} [Fintype Z] [Fintype J]

def pack (v : J → Space n Z) : Space n (Z × J) :=
  WithLp.toLp 2 fun i => v i.1.2.2 ((i.1.1,i.1.2.1),i.2)

def fiber (x : Space n (Z × J)) (j : J) : Space n Z :=
  WithLp.toLp 2 fun i => x ((i.1.1,(i.1.2,j)),i.2)

@[simp] theorem fiber_pack (v : J → Space n Z) : fiber (pack v) = v := rfl
@[simp] theorem pack_fiber (x : Space n (Z × J)) : pack (fiber x) = x := rfl

theorem pack_inner (v w : J → Space n Z) :
    inner ℂ (pack v) (pack w) = ∑ j, inner ℂ (v j) (w j) := by
  simp only [PiLp.inner_apply,Fintype.sum_prod_type_right]
  rw [sum_comm]
  rfl

theorem pack_norm (v : J → Space n Z) : ‖pack v‖^2 = ∑ j, ‖v j‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type_right]
  rw [sum_comm]
  rfl

def parallel (U : J → Gate (Space n Z)) : Gate (Space n (Z × J)) where
  toFun x := pack fun j => U j (fiber x j)
  invFun x := pack fun j => (U j).symm (fiber x j)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    have hf (j : J) : fiber (x+y) j = fiber x j + fiber y j := rfl
    simp only [hf,map_add]
    rfl
  map_smul' c x := by
    have hf (j : J) : fiber (c • x) j = c • fiber x j := rfl
    simp only [hf,map_smul]
    rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖pack (fun j => U j (fiber x j))‖^2 = _
    rw [pack_norm]
    simp only [LinearIsometryEquiv.norm_map]
    exact (pack_norm (fiber x)).symm

theorem parallel_pack (U : J → Gate (Space n Z)) (v : J → Space n Z) :
    parallel U (pack v) = pack fun j => U j (v j) := rfl

theorem bit_pack (h : BooleanFunction n) (v : J → Space n Z) :
    bitOracle _ h (pack v) = pack fun j => bitOracle Z h (v j) := rfl

def branches (r : ℕ) (U : J → BooleanFunction n → Gate (Space n Z)) : Prop :=
  ∀ {k : ℕ} (v : BooleanFunction n → J → Space n Z),
    Reaches (bitOracle (Z × J)) k (fun h => pack (v h)) →
    Reaches (bitOracle (Z × J)) (k+r) (fun h => pack fun j => U j h (v h j))

theorem branches.fixed (U : J → Gate (Space n Z)) :
    branches 0 (fun j _ => U j) := fun _ h => h.apply (parallel U)

theorem branches.append {s t : ℕ} {U V : J → BooleanFunction n → Gate (Space n Z)}
    (hU : branches s U) (hV : branches t V) :
    branches (s+t) (fun j h => (U j h).trans (V j h)) := by
  intro k v h
  rw [← Nat.add_assoc]
  exact hV _ (hU v h)

theorem Word.parallel {r : ℕ} {U : BooleanFunction n → Gate (Space n Z)}
    (hw : Word (bitOracle Z) r U) (J : Type*) [Fintype J] :
    branches r (fun _ : J => U) := by
  induction hw with
  | fixed P => exact branches.fixed (fun _ : J => P)
  | read => exact fun _ h => h.read
  | append a b ih₁ ih₂ => exact ih₁.append ih₂

end Coherent

end QGCT.Masking
