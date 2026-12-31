module

public import QGCT.Masking.QuerySparseProbe

/-!
# From a masked effect to a phase probe with a distinguished slice

The failure contraction is the complementary effect itself. Its
squared norm gives a probe whose score lies between the original
acceptance probability and twice that probability.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments
open Noise (combine emptyTable)
open scoped Classical

namespace Coherent.Sparsify

open Cycles (row energy observed)
open Fingerprint
open Coherent.Dense (mask mask_char mask_size Tuples)
open Coherent.Dense.Quadratic (Sparse)

variable {n m l c k t s q D B r : ℕ} {f g u : BooleanFunction n}
    {z : Fin m → BitString n} {δ ε : ℝ}
    {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem complement_bounds {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : Module.End ℂ H} (ha : A.IsSymmetric) (hb : IsEffect A) {x : H} (hx : ‖x‖ = 1) :
    prob A x ≤ 1 - ‖(1 - A : Module.End ℂ H) x‖^2 ∧
      1 - ‖(1 - A : Module.End ℂ H) x‖^2 ≤ 2 * prob A x := by
  change prob A x ≤ 1 - ‖x - A x‖^2 ∧ 1 - ‖x - A x‖^2 ≤ _
  have he : RCLike.re (inner ℂ x (A x)) = prob A x := rfl
  rw [norm_sub_sq (𝕜 := ℂ),he,hx]
  constructor <;> linarith only [ListFrame.effect_bound ha hb x,sq_nonneg ‖A x‖]

theorem masked_probe [Nonempty I] (Z : I → Tuples n k) (u : BooleanFunction n)
    {A : Module.End ℂ (Space n (Bool × I))} (ha : A.IsSymmetric) (hb : IsEffect A) :
    ∃ P : Probe n, P.k = k ∧ ∀ f,
      prob A (state (fun i => mask (Z i)) (combine u f)) ≤ P.score f ∧
      P.score f ≤ 2 * prob A (state (fun i => mask (Z i)) (combine u f)) := by
  let T := (1 - A : Module.End ℂ (Space n (Bool × I))) ∘ₗ embed Z u
  have he (x) : ‖T x‖^2 ≤ ‖x‖^2 :=
    (ListFrame.effect_bound (LinearMap.IsSymmetric.one.sub ha) hb.compl _).trans
      ((hb.compl _).2.trans_eq (embed_norm Z u x))
  let P : Probe n := ⟨k,I,(BitString n × Bool × I) × Bool,Z,T,he⟩
  refine ⟨P,rfl,fun f => ?_⟩
  have hh : P.score f =
      1 - ‖(1 - A : Module.End ℂ _) (state (fun i => mask (Z i)) (combine u f))‖^2 := by
    change 1 - ‖T (phase Z f)‖^2 = _
    unfold T
    rw [LinearMap.comp_apply,embed_phase]
  rw [hh]
  exact complement_bounds ha hb ((reaches _ (fun i => mask_size (Z i))).norm _)

def sliceSum (P : Probe n) (f : BooleanFunction n) (l : ℕ) (x : BitString n) :=
  ∑ b : Fin l → BitString n, P.score (row f (l+1) (Fin.cons x b))

theorem one_slice [NeZero m] (f : BooleanFunction n) (a : Fin 2 → BitString n)
    (hd : 0 < δ) (h : energy (l+1+(l+1)) k (row f 2 a) z g ≤ δ^2*(m:ℝ)^(2*k)) :
    ∃ (P : Probe n) (x : BitString n), P.k = k ∧
      (((2:ℝ)^n)^l)/2 ≤ sliceSum P f l x ∧ ∀ b, P.score (row g (l+1) b) ≤ 2*δ := by
  obtain ⟨A,u,x,ha,hb,hf,hg⟩ := turn f a hd h
  obtain ⟨P,hp,hP⟩ := masked_probe (fun w : Fin k → Fin m => z ∘ w) u ha hb
  refine ⟨P,x,hp,hf.trans ?_,fun b => (hP _).2.trans ?_⟩
  · exact sum_le_sum fun i _ => (hP _).1
  exact mul_le_mul_of_nonneg_left (hg b) (by norm_num)

def shiftTuple (x : BitString n) (l : ℕ) : Equiv.Perm (Fin l → BitString n) where
  toFun b i := shift x (b i)
  invFun b i := shift x (b i)
  left_inv b := by funext; simp only [shift_twice]
  right_inv b := by funext; simp only [shift_twice]

theorem shift_row (f : BooleanFunction n) (x : BitString n) (b : Fin c → BitString n) :
    translates (row f c b) x = row f c (shiftTuple x c b) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    funext y
    have hh : row f c (fun i => b i.succ) (shift x y) =
        row f c (fun i => shift x (b i.succ)) y := congrFun (ih _) y
    simp only [translates,row,combine,shiftTuple,Equiv.coe_fn_mk,hh,Noise.shift_assoc]
    rw [shift_comm (b 0) x]

theorem shift_slice (P : Probe n) (f : BooleanFunction n) (x y : BitString n) (l : ℕ) :
    sliceSum (P.shifted x) f l y = sliceSum P f l (shift x y) := by
  apply Fintype.sum_equiv (shiftTuple x l)
  intro b
  rw [Probe.shifted_score,shift_row]
  have he : shiftTuple x (l+1) (Fin.cons y b) = Fin.cons (shift x y) (shiftTuple x l b) := by
    funext i
    cases i using Fin.cases <;> simp only [shiftTuple,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ]
  rw [he]

end Coherent.Sparsify

end QGCT.Masking
