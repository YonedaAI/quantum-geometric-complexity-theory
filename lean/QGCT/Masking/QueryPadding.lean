module

public import QGCT.Masking.QueryBranches
public import QGCT.Masking.QueryRoute

/-!
# Padding a coherent experiment without changing the supplied table

The plus target eigenstate ignores every bit oracle. A fixed phase
flip converts it to the sign state before the active experiment. This
also works in superpositions indexed by an extra control register.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent

variable {n : ℕ} {Z J : Type*} [Fintype Z] [Fintype J]

def Waits (x : Space n Z) : Prop :=
  ∃ (v : Space n Z) (U : Gate (Space n Z)), U v = x ∧ ∀ h : BooleanFunction n, bitOracle Z h v = v

theorem Waits.reaches {x : Space n Z} (h : Waits x) (hx : ‖x‖ = 1) (k : ℕ) :
    Reaches (bitOracle Z) k (fun _ : BooleanFunction n => x) := by
  obtain ⟨v,U,rfl,hh⟩ := h
  have hv : ‖v‖ = 1 := (U.norm_map v).symm.trans hx
  have hr : Reaches (bitOracle Z) k (fun _ : BooleanFunction n => v) := by
    refine ⟨v,hv,fun _ => ident _,fun f => ?_⟩
    dsimp only
    induction k with
    | zero => rfl
    | succ k ih => rw [queryRun,ih,hh]; rfl
  exact hr.apply U

def mix (w : J → ℝ) (x : Space n Z) := pack fun j => (w j : ℂ) • x

theorem mix_norm {w : J → ℝ} (hw : ∑ j, w j ^ 2 = 1) {x : Space n Z} (hx : ‖x‖ = 1) :
    ‖mix w x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [mix,pack_norm,norm_smul,hx,Real.norm_eq_abs,sq_abs,hw]

theorem Waits.mix {x : Space n Z} (h : Waits x) (w : J → ℝ) : Waits (mix w x) := by
  obtain ⟨v,U,rfl,hh⟩ := h
  refine ⟨Coherent.mix w v,parallel (fun _ => U),?_,fun f => ?_⟩
  · simp only [Coherent.mix,parallel_pack,map_smul]
  simp only [Coherent.mix,bit_pack,map_smul,hh]

def kickMap (x : Space n Z) : Space n Z :=
  WithLp.toLp 2 fun i => tone i.2 * x i

theorem kick_inv (n : ℕ) (Z : Type*) [Fintype Z] :
    Function.Involutive (kickMap (n := n) (Z := Z)) := by
  intro v
  apply PiLp.ext
  intro i
  simp [kickMap,← mul_assoc]

def kick (n : ℕ) (Z : Type*) [Fintype Z] : Gate (Space n Z) where
  toFun := kickMap
  invFun := kickMap
  left_inv := kick_inv _ _
  right_inv := kick_inv _ _
  map_add' x y := by apply PiLp.ext; intro i; simp [kickMap,mul_add]
  map_smul' c x := by apply PiLp.ext; intro i; simp [kickMap,mul_left_comm]
  norm_map' x := by
    change ‖kickMap x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq,kickMap]

theorem Amplifier.start_waits (n m d : ℕ) : Waits (start n m d) := by
  refine ⟨kickMap (start n m d),kick n _,kick_inv _ _ _,fun f => ?_⟩
  apply PiLp.ext
  rintro ⟨⟨a,v,b⟩,c⟩
  rw [bitOracle_apply]
  cases b <;> simp [kickMap,start,← mul_assoc]

end Coherent

end QGCT.Masking
