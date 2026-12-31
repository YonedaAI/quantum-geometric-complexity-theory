module

public import QGCT.Masking.QueryVectorCubeDet

/-!
# A uniform quadratic-bit list of hyperplane covers on the Boolean cube
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

namespace Cube

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

def exclusive (P : (I → Bool) → Prop) (i : I) :=
  ∀ x y, P x → P y → (∀ b, b≠i → x b = y b) → x = y

def functional (M : Matrix I I K) (a : I) : (I → K) →ₗ[K] K where
  toFun x := (M.updateRow a x).det
  map_add' := M.det_updateRow_add a
  map_smul' := M.det_updateRow_smul a

omit [Fintype I] in
theorem excludes (f : (I → K) →ₗ[K] K) (i : I) (hi : f (Pi.single i 1) ≠ 0) :
    exclusive (fun x => f (row K x) = 0) i := by
  intro x y hx hy h
  have he : row K x - row K y = (row K x i - row K y i) • Pi.single i 1 := by
    funext b
    by_cases hb : b = i
    · simp [hb]
    simp [hb,row,h b hb]
  have hh := congrArg f he
  rw [map_sub,map_smul,hx,hy,sub_zero,smul_eq_mul,eq_comm,mul_eq_zero] at hh
  have hu := sub_eq_zero.mp (hh.resolve_right hi)
  funext b
  by_cases hb : b=i
  · subst b
    cases hx' : x i <;> cases hy' : y i <;> simp_all [row]
  exact h b hb

theorem cover (f : (I → K) →ₗ[K] K) (i : I) (hi : f (Pi.single i 1) ≠ 0) :
    ∃ C : Code I, exclusive (accepts C) i ∧
      ∀ x, f (row K x) = 0 → accepts C x := by
  let S := Set.range (row K (I:=I)) ∩ (LinearMap.ker f : Set (I → K))
  have hl : Submodule.span K S ≤ LinearMap.ker f := Submodule.span_le.mpr Set.inter_subset_right
  obtain ⟨B,a,hd,ha,hs⟩ := extension S Set.inter_subset_left i (fun h => hi (hl h))
  let M := matrix K B
  let g := functional M a
  have hg : g (Pi.single i 1) ≠ 0 := by
    change (M.updateRow a _).det ≠ 0
    change M a = Pi.single i 1 at ha
    rw [← ha,Matrix.updateRow_eq_self]
    exact hd
  have he : accepts (code K B a) = fun x => g (row K x)=0 :=
    funext fun x => propext (accepts_iff K B a x)
  refine ⟨code K B a,?_,?_⟩
  · rw [he]
    exact excludes _ _ hg
  rw [he]
  have hm : Submodule.span K {x | ∃ b, b ≠ a ∧ M b = x} ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,hb,rfl⟩
    exact Matrix.det_updateRow_eq_zero hb
  exact fun x hx => hm (hs ⟨⟨x,rfl⟩,hx⟩)

def cost (n : ℕ) := n*n+n+(n*n+1)

theorem factorial_bound (n : ℕ) : n.factorial+1 ≤ 2^(n*n+1) := by
  have hh : n.factorial ≤ 2^(n*n) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  rw [pow_succ]
  have hp : 0 < (2:ℕ)^(n*n) := by positivity
  omega

theorem card_code : Fintype.card (Code I) ≤ 2^cost (Fintype.card I) := by
  simp only [Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    cost,pow_add,pow_mul,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul Nat.lt_two_pow_self.le
    (by simpa [pow_succ,pow_mul] using factorial_bound (Fintype.card I)))

end Cube

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
