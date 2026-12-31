module

public import QGCT.Consistency.Borders

/-!
# Filling intervals with prescribed separated bits

At the first mark, a suitable prefix ends no later than three
places after it. The next mark is twelve or more places away.
If the remaining interval would be too short to recur, the
first mark is already the last and a one-mark lemma suffices.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.LocalBits

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning QGCT.Consistency.Fragment Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


variable {R : Pattern}

theorem first_bit (i : ℕ) (hb : i = 0 → b = true) :
    ∃ x : Word, x.length ≤ i+3 ∧ x[i]? = some b ∧ Clean x true := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i ≤ 3
    · exact early hi hb
    obtain ⟨x,hx,he,h⟩ := ih (i-3) (by omega) (by omega)
    refine ⟨[true,false,false] ++ x,by rw [List.length_append]; simp; omega,?_,
      (clean (one _)).pre h⟩
    exact (List.getElem?_append_right (by simp; omega :
      [true,false,false].length ≤ i)).trans he

theorem single_fill (hn : 8 ≤ n) (hi : i < n) (hb : Legal n i b) :
    ∃ x : Word, x.length = n ∧ x[i]? = some b ∧ Clean x true := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    by_cases hh : n ≤ 10
    · exact small hn hh hi hb
    by_cases hm : i ≤ 3
    · obtain ⟨x,hx,he,h⟩ := early hm hb.1
      have hi : i < x.length := (List.getElem?_eq_some_iff.mp he).choose
      obtain ⟨y,hy,hv⟩ := flexible (n := n-x.length) (by omega)
      exact ⟨x ++ y,by rw [List.length_append,hy]; omega,
        (List.getElem?_append_left hi).trans he,h.pre (clean hv)⟩
    have hg : Legal (n-3) (i-3) b :=
      ⟨by omega,fun h => hb.2.1 (by omega),fun h => hb.2.2 (by omega)⟩
    obtain ⟨x,hx,he,h⟩ := ih (n-3) (by omega) (by omega) (by omega) hg
    refine ⟨[true,false,false] ++ x,by rw [List.length_append,hx]; simp; omega,?_,
      (clean (one _)).pre h⟩
    exact (List.getElem?_append_right (by simp; omega :
      [true,false,false].length ≤ i)).trans he

theorem fill {p : ℕ} (hp : Begins R p) (hq : Ends R q) (hl : p+8 ≤ q) :
    ∃ x : Word, p+x.length = q ∧ AgreesAt R p x ∧ Clean x true := by
  let S := R.sites.filter fun i => p ≤ i ∧ i < q
  by_cases he : S.Nonempty
  swap
  · obtain ⟨x,hx,hv⟩ := flexible (n := q-p) (by omega)
    exact ⟨x,by omega,fun i hi hm => False.elim
      (he ⟨_,mem_filter.mpr ⟨hm,by omega,by omega⟩⟩),clean hv⟩
  let k := S.min' he
  obtain ⟨hk,ha,hb⟩ := mem_filter.mp (show k ∈ S from S.min'_mem he)
  have hu (i) (hi : i ∈ R.sites) (h : p ≤ i) (h' : i < q) :
      k = i ∨ k+11 < i := by
    have h₀ : k ≤ i := S.min'_le _ (mem_filter.mpr ⟨hi,h,h'⟩)
    exact h₀.eq_or_lt.imp_right (R.apart k hk i hi)
  have hv : k-p = 0 → R.want k = true := fun h =>
    (show k = p by omega).symm ▸ hp (by rwa [←show k = p by omega])
  by_cases hh : k+11 ≤ q
  · obtain ⟨x,hx,he,h⟩ := first_bit (k-p) hv
    have hj : k-p < x.length := (List.getElem?_eq_some_iff.mp he).choose
    have hm : AgreesAt R p x := by
      intro i hi hs
      have := hu _ hs (by omega) (by omega)
      rwa [show i = k-p by omega,show p+(k-p) = k by omega]
    have hp' : Begins R (p+x.length) := by
      intro hs
      have := hu _ hs (by omega) (by omega)
      omega
    obtain ⟨y,hy,hy',h'⟩ := fill hp' hq (by omega)
    exact ⟨_,by rw [List.length_append,←Nat.add_assoc,hy],hm.append hy' rfl,h.pre h'⟩
  have hg : Legal (q-p) (k-p) (R.want k) :=
    ⟨hv,fun h => (hq _ hk).1 (by omega),fun h => (hq _ hk).2 (by omega)⟩
  obtain ⟨x,hx,he,h⟩ := single_fill (by omega) (by omega) hg
  refine ⟨x,by omega,?_,h⟩
  intro i hi hs
  have := hu _ hs (by omega) (by omega)
  rwa [show i = k-p by omega,show p+(k-p) = k by omega]
termination_by q-p
decreasing_by omega

end QGCT.Consistency.LocalBits
