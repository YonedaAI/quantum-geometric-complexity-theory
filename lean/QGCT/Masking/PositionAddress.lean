module

public import QGCT.Masking.PositionAvoidance
public import QGCT.Masking.Padding

/-!
# A single address function for many pools of translated inputs

A cube input has k coefficient words, a final argument word and an
address. For each translated pool retain just the argument words whose
translated address agrees with the prescribed function. The same
low-degree polynomial makes all these retained sets small.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Positions

abbrev Pool (n : ℕ) := Finset (BitString n)
abbrev Family (n : ℕ) := Finset (Pool n)
abbrev Width (k m r : ℕ) := k*m+m+r
abbrev Offset (m r : ℕ) := BitString m × BitString r

variable {m k r : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]

def widen (r : ℕ) (y : BitString m) : BitString r :=
  fun i => if hi : i.val < m then y ⟨i.val,hi⟩ else false

theorem widen_injective (h : m ≤ r) : Function.Injective (widen (m := m) r) := by
  intro y y' he
  funext i
  simpa [widen,i.isLt] using congrFun he (Fin.castLE h i)

def offset (k m r : ℕ) (x : BitString (Width k m r)) : Offset m r :=
  (argumentWord k m (front (k*m+m) r x),back (k*m+m) r x)

def move (u v : Offset m r) : Offset m r := (shift u.1 v.1,shift u.2 v.2)

theorem offset_shift (a x : BitString (Width k m r)) :
    offset k m r (shift a x) = move (offset k m r a) (offset k m r x) := rfl

def positions (k m r : ℕ) (D : Pool (Width k m r)) (u : Offset m r) : Finset (Offset m r) :=
  D.image fun x => move u (offset k m r x)

def visible (A : BitString m → BitString r) (D : Pool (Width k m r))
    (u : Offset m r) : Finset (BitString m) :=
  ((positions k m r D u).filter fun v => A v.1 = v.2).image Prod.fst

def Sparse (k : ℕ) (A : BitString m → BitString r) (F : Family (Width k m r)) : Prop :=
  ∀ D ∈ F, ∀ u, (visible (k := k) A D u).card ≤ k

theorem mem_visible {D : Pool (Width k m r)} {x : BitString (Width k m r)} (hx : x ∈ D)
    {A : BitString m → BitString r} {a : BitString (Width k m r)}
    (h : A (offset k m r (shift a x)).1 = (offset k m r (shift a x)).2) :
    (offset k m r (shift a x)).1 ∈ visible (k := k) A D (offset k m r a) :=
  mem_image.mpr ⟨offset k m r (shift a x),
    mem_filter.mpr ⟨mem_image.mpr ⟨x,hx,rfl⟩,h⟩,rfl⟩

variable (b : BinaryBasis r K)

def address (m : ℕ) (z : Fin (k+1) → K) (y : BitString m) : BitString r :=
  (encode b).symm (evaluate z (encode b (widen r y)))

/-- The family may contain pools of very different sizes. Each pool
uses its own matching permutation of the translations. -/
theorem exists_sparse_address [DecidableEq K] [Fintype K]
    (hm : m ≤ r) (F : Family (Width k m r))
    (hc : 2^(m+r) * ∑ D ∈ F, D.card^(k+1) < (2^r)^(k+1)) :
    ∃ z : Fin (k+1) → K, Sparse k (address b m z) F := by
  let D (i : F × Offset m r) := positions k m r i.1.val i.2
  have hh : ∑ i, (D i).card^(k+1) < (Fintype.card K)^(k+1) := by
    have he : Fintype.card K = 2^r := by
      rw [← Fintype.card_congr (encode b)]
      simp [BitString]
    rw [he,Fintype.sum_prod_type]
    refine lt_of_le_of_lt ?_ hc
    rw [mul_sum,← sum_coe_sort F]
    apply sum_le_sum
    intro S _
    refine le_trans (b := ∑ _ : Offset m r, S.val.card^(k+1)) (sum_le_sum ?_) ?_
    · intro u _
      exact Nat.pow_le_pow_left card_image_le _
    simp [Offset,BitString,pow_add]
  obtain ⟨z,hz⟩ := graph_avoidance D Prod.fst (encode b ∘ widen r)
    ((encode b).injective.comp (widen_injective hm)) (fun u => encode b u.2) hh
  refine ⟨z,fun S hs u => ?_⟩
  have heq : visible (k := k) (address b m z) S u =
      exposed Prod.fst (encode b ∘ widen r) (fun v : Offset m r => encode b v.2) z
        (D (⟨S,hs⟩,u)) := by
    unfold visible exposed
    congr 1
    apply filter_congr
    intro v _
    exact (encode b).symm_apply_eq
  rw [heq]
  exact hz _

end Positions

end QGCT.Masking
