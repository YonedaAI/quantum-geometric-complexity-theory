module

public import QGCT.Spans.Variation

/-!
# Bounding the mean price omitted beyond a trace cutoff
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

variable {S : Pool n}

def average (r : Row n) (S : Pool n) :=
  (flat n).mean (fun x => r.charge S x.val)

def spent (r : Row n) (S : Pool n) (C : Code n) :=
  r.value (base C ∪ S) - r.value S

theorem average_pos (r : Row n) (S : Pool n) : 0 ≤ average r S :=
  Law.nonneg _ fun _ => r.nonneg _ _

theorem spent_pos (r : Row n) (S : Pool n) (C : Code n) : 0 ≤ spent r S C :=
  sub_nonneg.mpr (r.mono Set.subset_union_right)

theorem spent_covers (r : Row n) (S : Pool n) (h : C.Fits r.points g) :
    r.charge S g ≤ spent r S C := by
  obtain ⟨a,ha,he⟩ := h
  unfold Row.charge spent
  rw [← r.agree S he]
  exact sub_le_sub (r.mono (Set.insert_subset (Or.inl (incl C ha)) Set.subset_union_right)) le_rfl

theorem first_difference (r : Row n) (S : Pool n) (x : Lin n) (h : C.Fits r.points x.val) :
    max 0 (average r S - spent r S C) ≤
      (flat n).mean (fun g => diff r S g.val x) := by
  have ht : average r S = (flat n).mean (fun g => r.charge S (plus g.val x.val)) := by
    rw [average,flat,← move (linear n) (fun g => r.charge S g.val) x]
    apply Restrictions.mean_congr
    intro g
    change r.charge S (plus x.val g.val) = _
    rw [plus_comm]
  apply max_le (Law.nonneg _ fun _ => le_max_left _ _)
  refine le_trans (sub_le_sub le_rfl (spent_covers r S h)) ?_
  rw [ht,← (flat n).const (r.charge S x.val),← Law.sub]
  apply Law.mono
  intro g
  rw [Law.const]
  exact le_max_right _ _

theorem omission (r : Row n) (hs : inputs n ⊆ S) (hk : r.points.card ≤ k) (hc : Linear C) :
    count C r.points * max 0 (average r S - spent r S C) ≤ (4:ℝ)^k * bill r S := by
  let P := fun (a : Word r.points) (x : Lin n) => snap r.points x.val = a
  let W := max 0 (average r S - spent r S C)
  let F (x : Lin n) := (flat n).mean fun g => diff r S g.val x
  have hh : ∑ _ ∈ catalog C r.points, W ≤ 2^k * (flat n).mean F := by
    refine (flat n).separate_scale _ P
      (fun _ => Law.nonneg _ (fun _ => le_max_left _ _))
      (fun _ _ _ _ _ ha hb => ha.symm.trans hb) ?_ (fun _ _ => le_max_left _ _)
      (by positivity) ?_
    · intro a ha x hx
      exact first_difference r S x (realized.mp ((show snap r.points x.val = a from hx).symm ▸ ha))
    intro a ha
    obtain ⟨g,hg,rfl⟩ := represented.mp ha
    have hp : (flat n).prob (fun x => Match r.points x.val g) =
        (flat n).prob (P (snap r.points g)) :=
      Law.pr_congr _ fun _ => (snap_eq _ _ _).symm
    rw [← hp]
    exact (trace_naive (linear n) r.points g (hc hg)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (Law.pr_nonneg _ _))
  rw [sum_const,nsmul_eq_mul] at hh
  refine hh.trans ?_
  unfold F
  rw [Law.comm (flat n) (flat n) (fun x g => diff r S g.val x)]
  refine (mul_le_mul_of_nonneg_left ((flat n).le_const (variations r hk hs)) (by positivity :
      (0:ℝ) ≤ 2^k)).trans ?_
  rw [← mul_assoc,← mul_pow]
  norm_num

end QGCT.Spans
