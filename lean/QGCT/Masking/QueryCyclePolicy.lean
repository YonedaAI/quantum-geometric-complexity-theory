module

public import QGCT.Masking.QueryCycleLaw

/-!
# Adaptive queries to the XOR of independent translates

An address may depend on the entire previous transcript. For each
fixed table the policy has a unique realized path. This identifies
the individual path counts and proves normalization of the law.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Cycles

variable {n c d : ℕ}

structure Policy (n d : ℕ) where
  addr : BitString d → Fin d → BitString n
  past : ∀ i y z, (∀ j, j < i → y j = z j) → addr y i = addr z i

namespace Policy

def fixed (xs : Fin d → BitString n) : Policy n d where
  addr _ := xs
  past _ _ _ _ := rfl

def after (P : Policy n (d+1)) (b : Bool) : Policy n d where
  addr y i := P.addr (Fin.cons b y) i.succ
  past i y z h := P.past _ _ _ (by
    intro j hj
    cases j using Fin.cases with
    | zero => simp
    | succ j => simp [h j (Fin.succ_lt_succ_iff.mp hj)])

def consistent (P : Policy n d) (f : BooleanFunction n) (y : BitString d) :=
  ∀ i, f (P.addr y i) = y i

theorem path (P : Policy n d) (f : BooleanFunction n) : ∃! y, P.consistent f y := by
  induction d with
  | zero =>
    refine ⟨fun _ => false,fun i => Fin.elim0 i,?_⟩
    exact fun _ _ => Subsingleton.elim _ _
  | succ d ih =>
    let b := f (P.addr (fun _ => false) 0)
    have first (y) : f (P.addr y 0) = b := by
      exact congrArg f (P.past 0 y _ (by intro i hi; simp at hi))
    obtain ⟨y,hy,hu⟩ := ih (P.after b)
    refine ⟨Fin.cons b y,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using first (Fin.cons b y)
      | succ i =>
        rw [Fin.cons_succ]
        exact hy i
    intro z hz
    have h₀ := (hz 0).symm.trans (first z)
    have he : Fin.cons b (Fin.tail z) = z := by rw [← h₀,Fin.cons_self_tail]
    have ht : (P.after b).consistent f (Fin.tail z) := by
      intro i
      simp only [after,he]
      exact hz i.succ
    exact he.symm.trans (by rw [hu _ ht])

def count (P : Policy n d) (f : BooleanFunction n) (c : ℕ) (y : BitString d) :=
  hits f c (P.addr y) y

theorem count_nonneg (P : Policy n d) (f : BooleanFunction n) (c : ℕ) (y : BitString d) :
    0 ≤ P.count f c y := sum_nonneg fun _ _ => by split <;> norm_num

theorem total_count (P : Policy n d) (f : BooleanFunction n) (c : ℕ) :
    ∑ y, P.count f c y = ((2:ℝ)^n)^c := by
  simp only [count,hits]
  rw [sum_comm]
  have he (a : Fin c → BitString n) : (∑ y, if outcomes f c (P.addr y) a = y then (1:ℝ) else 0) = 1 := by
    obtain ⟨z,hz,hu⟩ := P.path (row f c a)
    rw [sum_eq_single_of_mem z (mem_univ _)]
    · exact ite_eq_left (funext hz)
    intro y _ hy
    exact ite_eq_right fun h => hy (hu y (fun i => congrFun h i))
  simp only [he,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,mul_one]

def tv (P : Policy n d) (f g : BooleanFunction n) (c : ℕ) :=
  (∑ y, |P.count f c y - P.count g c y|) / (2*((2:ℝ)^n)^c)

theorem tv_le_one (P : Policy n d) (f g : BooleanFunction n) (c : ℕ) : P.tv f g c ≤ 1 := by
  unfold tv
  rw [div_le_iff₀ (by positivity),one_mul,two_mul,← P.total_count f c]
  have hh (y) : |P.count f c y - P.count g c y| ≤ P.count f c y + P.count g c y := by
    simpa only [abs_of_nonneg (P.count_nonneg f c y),abs_of_nonneg (P.count_nonneg g c y)]
      using abs_sub (P.count f c y) (P.count g c y)
  apply (sum_le_sum (fun y _ => hh y)).trans
  rw [sum_add_distrib,P.total_count,P.total_count]

end Policy

end Coherent.Cycles

end QGCT.Masking
