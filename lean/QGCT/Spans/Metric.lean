module

public import QGCT.Spans.Maximum

/-!
# Mean positive translation differences of a wire price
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

open Restrictions

abbrev Lin (n : ℕ) := (linear n).words

def flat (n : ℕ) := draw (linear n)

theorem move (C : Code n) (f : C.words → ℝ) (g : C.words) :
    (draw C).mean (fun x => f (C.shift g x)) = (draw C).mean f := by
  unfold draw
  rw [uniform_mean,uniform_mean,Equiv.sum_comp (C.shift g) f]

variable {S : Pool n}

def diff (r : Row n) (S : Pool n) (g : BooleanFunction n) (x : Lin n) :=
  max 0 (r.charge S (plus g x.val) - r.charge S x.val)

def length (r : Row n) (S : Pool n) (g : BooleanFunction n) :=
  (flat n).mean (diff r S g)

theorem diff_match (r : Row n) (S : Pool n) (x : Lin n) (h : Match r.points f g) :
    diff r S f x = diff r S g x := by
  have he : Match r.points (plus f x.val) (plus g x.val) :=
    fun y hy => by simp only [plus,h y hy]
  unfold diff Row.charge
  rw [r.agree S he]

theorem length_match (r : Row n) (S : Pool n) (h : Match r.points f g) :
    length r S f = length r S g := mean_congr _ fun x => diff_match r S x h

theorem length_pos (r : Row n) (S : Pool n) (g : BooleanFunction n) :
    0 ≤ length r S g := Law.nonneg _ fun _ => le_max_left _ _

theorem triangle (r : Row n) (S : Pool n) (f : BooleanFunction n)
    (hg : g ∈ (linear n).words) :
    length r S (plus f g) ≤ length r S f + length r S g := by
  let t := (linear n).shift ⟨g,hg⟩
  have hh (x : Lin n) : diff r S (plus f g) x ≤
      diff r S f (t x) + diff r S g x := by
    have he : (t x).val = plus g x.val := rfl
    simp only [diff,he,plus_assoc]
    refine max_le (add_nonneg (le_max_left _ _) (le_max_left _ _)) ?_
    refine le_trans ?_ (add_le_add (le_max_right _ _) (le_max_right _ _))
    exact le_of_eq (by ring)
  have he := (flat n).mono hh
  rw [Law.add] at he
  exact he.trans_eq (congrArg (· + length r S g)
    (move (linear n) (diff r S f) ⟨g,hg⟩))

theorem path (r : Row n) (S : Pool n) (A : Finset (Fin n)) :
    length r S (bundle A) ≤ ∑ i ∈ A, length r S (lit i) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [bundle_empty,sum_empty]
    exact Law.le_const _ fun x => by simp [diff,zero_left]
  | @insert i A hi ih =>
    rw [bundle_insert hi,sum_insert hi]
    exact (triangle r S (lit i) (show bundle A ∈ (linear n).words from ⟨A,rfl⟩)).trans
      (add_le_add le_rfl ih)

end QGCT.Spans
