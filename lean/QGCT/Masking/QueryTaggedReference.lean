module

public import QGCT.Masking.QueryTaggedWindows

/-!
# One polynomial-size choice covering almost every permitted edit

The candidate edits can be any finite family, including a full
constant-weight layer. A polynomial choice of the precision parameter
t keeps the circuit size polynomial while bounding the fraction of
exceptional edits by two to the power −t.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Tagged

variable {n d t : ℕ} {A : Finset (BitString n)} {v : BooleanFunction n}

def order (n d t : ℕ) := 1+t+(1+(n+1)*d + n*width d)

def coefficients (n d t : ℕ) := 2*order n d t*width d

def gates (n d t : ℕ) := 2 + evalCost n (coefficients n d t)

def price (n d t : ℕ) := 1+(2*d+1)*(n+gates n d t+4)+gates n d t+8

theorem price_poly {D T : ℕ → ℕ} (hd : PolynomiallyBounded D) (ht : PolynomiallyBounded T) :
    PolynomiallyBounded (fun n => price n (D n) (T n)) := by
  unfold price gates evalCost stepCost coefficients order width
  fun_prop

theorem reference (hn : 0 < n) (hd : 0 < d) (t : ℕ) (F : Finset (Finset (BitString n))) :
    ∃ v : BooleanFunction n, size v ≤ gates n d t ∧ Oscillation.Good (width d) v ∧
      2^t * #{E ∈ F | ¬ Satisfies v d (order n d t) E} ≤ #F := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : Fintype (WordField n) := Fintype.ofEquiv _ (encode (wordBasis n))
  let b := wordBasis n
  let i := (⟨0,hn⟩ : Fin n)
  let Z := Fin (coefficients n d t) → WordField n
  let v := fun z : Z => Oscillation.table b i z
  let G := univ.filter (fun z => Oscillation.Good (width d) (v z))
  let B := fun E => univ.filter (fun z => ¬ Satisfies (v z) d (order n d t) E)
  have hw : 0 < width d := by unfold width;positivity
  have hh : Fintype.card Z ≤ 2 * #G := by
    apply Restricted.regular b i hw
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by unfold order;omega))
  have hg : G.Nonempty := card_pos.mp (by have := Fintype.card_pos (α := Z);omega)
  have hb (E) (_ : E ∈ F) : 2*2^t * #(B E) ≤ Fintype.card Z := by
    have hi : 2*2^t*(Fintype.card (Pattern n d)*(2^n)^width d) ≤ 2^order n d t := by
      simp only [order,Pattern,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
        Fintype.card_bool,← pow_mul,pow_add,pow_one]
      exact le_of_eq (by ring)
    exact Restricted.few b i (windows E d) hw (by unfold order;omega)
      (le_refl (coefficients n d t)) hi
  obtain ⟨z,hz,h⟩ := Restricted.many F G B hh hg hb
  refine ⟨v z,Oscillation.table_size b i z,(mem_filter.mp hz).2,?_⟩
  simpa [B] using h

theorem reference_size (ha : #A = 2*d+1) (hv : size v ≤ gates n d t) :
    size (table (broadcast A v) v) ≤ price n d t := by
  have hu := (Cycles.row_bounds v (Recovery.labels A)).1 hv
  apply (table_size ..).trans
  apply Nat.add_le_add_right
  apply Nat.add_le_add _ hv
  simpa only [broadcast,ha] using hu

end Coherent.Tagged

end QGCT.Masking
