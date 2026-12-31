module

public import QGCT.Spans.Metric

/-!
# Two random linear operands bound the sum of projection differences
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

def toll (r : Row n) (S : Pool n) (x y : Lin n) :=
  r.charge (insert y.val (insert x.val S)) (plus y.val x.val)

def bill (r : Row n) (S : Pool n) :=
  (flat n).mean (fun x => (flat n).mean (toll r S x))

theorem toll_pos (r : Row n) (S : Pool n) (x y : Lin n) : 0 ≤ toll r S x y :=
  r.nonneg _ _

theorem bill_pos (r : Row n) (S : Pool n) : 0 ≤ bill r S :=
  Law.nonneg _ fun x => Law.nonneg _ (toll_pos _ _ x)

theorem toll_le (p : Model n I) (hs : inputs n ⊆ S) (x y : Lin n) :
    ∑ i, toll (p.row i) S x y ≤ 4 := by
  let T := insert y.val (insert x.val S)
  have ht : S ⊆ T := (Set.subset_insert _ _).trans (Set.subset_insert _ _)
  have hh := (p.fee univ).pair (hs.trans ht)
    (show y.val ∈ T from Set.mem_insert _ _)
    (show x.val ∈ T from Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  change p.total univ T (plus y.val x.val) ≤ _
  rw [Model.total_eq]
  linarith

theorem bill_le (p : Model n I) (hs : inputs n ⊆ S) : ∑ i, bill (p.row i) S ≤ 4 := by
  unfold bill
  rw [← Law.sum (flat n) univ (fun i x => (flat n).mean (toll (p.row i) S x))]
  apply Law.le_const
  intro x
  rw [← Law.sum (flat n) univ (fun i => toll (p.row i) S x)]
  exact Law.le_const _ (toll_le p hs x)

theorem pay_diff (r : Row n) (hs : inputs n ⊆ S)
    (x y : Lin n) (i : Fin n) (h : Match r.points y.val (lit i)) :
    diff r S (lit i) x ≤ toll r S x y := by
  rw [← diff_match r S x h]
  apply max_le (toll_pos _ _ _ _)
  have hi : lit i ∈ insert x.val S :=
    Set.mem_insert_of_mem _ (hs (show lit i ∈ inputs n from ⟨i,rfl⟩))
  have he := insert_free r _ _ hi h
  have hh := r.mono (Set.insert_subset_insert (a := plus y.val x.val)
    ((Set.subset_insert x.val S).trans (Set.subset_insert y.val (insert x.val S))))
  unfold toll Row.charge
  rw [he]
  linarith only [hh]

theorem variations (r : Row n) (hk : r.points.card ≤ k) (hs : inputs n ⊆ S)
    (g : Lin n) : length r S g.val ≤ 2^k * bill r S := by
  obtain ⟨A,ha,hi⟩ := compact r.points g.property
  rw [← length_match r S ha]
  refine (path _ _ _).trans ?_
  unfold length bill
  rw [← Law.sum (flat n) A (fun i => diff r S (lit i)),← Law.scale]
  apply Law.mono
  intro x
  let P (i : Fin n) (y : Lin n) := Match r.points y.val (lit i)
  refine (flat n).separate_scale A P (toll_pos _ _ x) ?_ (fun i _ y => pay_diff r hs x y i)
    (fun _ _ => le_max_left _ _) (by positivity) ?_
  · exact fun i h₁ j h₂ y hy hz => hi i h₁ j h₂ fun z hu => (hy z hu).symm.trans (hz z hu)
  intro i _
  exact (trace_naive (linear n) r.points _ (basic i)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk)
      ((flat n).pr_nonneg (P i)))

end QGCT.Spans
