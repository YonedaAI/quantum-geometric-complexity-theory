module

public import QGCT.Masking.QueryFreeScale
public import QGCT.Masking.QueryThreshold

/-!
# A hybrid inequality for independent XOR-row factors

Ordinary comparisons at tolerance ε imply c-fold comparisons at
tolerance c ε. The query count stays unchanged, since each of the
other fixed rows is absorbed into known gates. This transfers the
general order and precision necessities to all fixed powers.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open Noise (combine)
open scoped Classical

namespace Coherent.Free

open Cycles (row observed)

variable {n c t : ℕ} {ε : ℝ} {f g : BooleanFunction n}

theorem raw_single (h : Coherent.Close f g t ε) (E : Experiment n t) :
    |(∑ a, E.accept (translates f a)) - ∑ a, E.accept (translates g a)| ≤ ε * 2^n :=
  h E.Z E.x E.unit E.U E.A E.symm E.effect

theorem first (h : Coherent.Close f g t ε) (E : Experiment n t) (v : BooleanFunction n) :
    |(∑ a, E.accept (combine (translates f a) v)) -
      ∑ a, E.accept (combine (translates g a) v)| ≤ ε*2^n := by
  have hh (w : BooleanFunction n) : combine w v = combine v w := by
    funext x
    exact Bool.xor_comm ..
  simp_rw [hh,← masked_eval]
  exact raw_single h _

theorem hybrid (h : Coherent.Close f g t ε) (c : ℕ) (E : Experiment n t) :
    |observed E f c - observed E g c| ≤ c * ε * ((2:ℝ)^n)^c := by
  induction c generalizing E with
  | zero => simp [observed,row]
  | succ c ih =>
    let M (p q : BooleanFunction n) (a : BitString n) (b : Fin c → BitString n) :=
      E.accept (combine (translates p a) (row q c b))
    have hu (p : BooleanFunction n) : observed E p (c+1) = ∑ a, ∑ b, M p p a b := by
      rw [observed,sum_cons]
      simp only [row,Fin.cons_zero,Fin.cons_succ,M]
    have hl : |(∑ a, ∑ b, M f f a b) - ∑ a, ∑ b, M g f a b| ≤
        ((2:ℝ)^n)^c * (ε*2^n) := by
      rw [sum_comm,sum_comm (f := M g f),← sum_sub_distrib]
      apply (abs_sum_le_sum_abs ..).trans
      have hh (b) : |(∑ a, M f f a b) - ∑ a, M g f a b| ≤ ε*2^n := first h E _
      simpa only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using sum_le_sum (s := univ) fun b _ => hh b
    have hr : |(∑ a, ∑ b, M g f a b) - ∑ a, ∑ b, M g g a b| ≤
        (2:ℝ)^n * (c * ε * ((2:ℝ)^n)^c) := by
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs ..).trans
      have hh (a) : |(∑ b, M g f a b) - ∑ b, M g g a b| ≤ c * ε * ((2:ℝ)^n)^c := by
        simpa only [observed,M,masked_eval] using ih (masked E (translates g a))
      simpa only [sum_const,card_univ,rows,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using
        sum_le_sum (s := univ) fun a _ => hh a
    rw [hu,hu]
    apply (abs_sub_le ..).trans ((add_le_add hl hr).trans_eq ?_)
    rw [Nat.cast_succ,pow_succ]
    ring

theorem of_close (h : Coherent.Close f g t ε) (c : ℕ) : Agrees f g c t (c * ε) := by
  intro E
  rw [Dense.distance,abs_sub_comm,div_le_iff₀ (by positivity)]
  exact hybrid h c E

theorem one_iff : Agrees f g 1 t ε ↔ Coherent.Close f g t ε := by
  refine ⟨?_,fun h => by simpa only [Nat.cast_one,one_mul] using of_close h 1⟩
  intro h Z hZ x hx U A hs ha
  let E : Experiment n t := ⟨Z,x,hx,U,A,hs,ha⟩
  have he (p : BooleanFunction n) : observed E p 1 = ∑ a, E.accept (translates p a) := by
    rw [observed,sum_cons]
    apply sum_congr rfl
    intro a _
    rw [Fintype.sum_unique]
    congr 1
    funext y
    simp [row,combine]
  have hh := h.raw E
  rw [he,he,abs_sub_comm,pow_one] at hh
  exact hh

end Coherent.Free

end QGCT.Masking
