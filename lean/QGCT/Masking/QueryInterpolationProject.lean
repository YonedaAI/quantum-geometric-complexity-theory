module

public import QGCT.Masking.QueryAlternative

/-!
# Partial truth tables under parity projection

An averaging lemma for interpolation on an arbitrary set of labelled
addresses. Each extra coordinate can halve the number of unresolved
ordered pairs. We only use the existence of these projections.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity
open scoped Classical

namespace Coherent.Interpolation

open Amplifier

variable {n k : ℕ} {T : Finset (BitString n × BitString n)} {S : Finset (BitString n)}

def score (T : Finset (BitString n × BitString n)) (w : BitString n) :=
  ∑ xy ∈ T, chi xy.1 w * chi xy.2 w

theorem split (h : ∀ xy ∈ T, xy.1 ≠ xy.2) :
    ∃ w : BitString n, 2 * #(T.filter (fun xy => character w xy.1 = character w xy.2)) ≤ #T := by
  have hz : ∑ w, score T w = 0 := by
    unfold score
    rw [sum_comm]
    exact sum_eq_zero (fun xy hxy => by rw [orthogonality,ite_eq_right (h xy hxy)])
  obtain ⟨w,_,hw⟩ := exists_min_image univ (score T) univ_nonempty
  have hh : score T w ≤ 0 := by
    by_contra! hp
    exact (sum_pos (fun x hx => hp.trans_le (hw x hx)) univ_nonempty).ne' hz
  refine ⟨w,?_⟩
  have he : score T w + #T =
      2 * (#(T.filter (fun xy => character w xy.1 = character w xy.2)) : ℤ) := by
    simp only [score,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum]
    rw [show (#T:ℤ) = ∑ _ ∈ T, (1:ℤ) by simp,← sum_add_distrib]
    apply sum_congr rfl
    intro xy _
    rw [chi_comm _ w,chi_comm _ w,← character_zs,← character_zs]
    cases character w xy.1 <;> cases character w xy.2 <;> decide
  omega

def project (W : Fin k → BitString n) (x : BitString n) : BitString k :=
  fun i => character (W i) x

theorem shrink (h : ∀ xy ∈ T, xy.1 ≠ xy.2) (k : ℕ) :
    ∃ W : Fin k → BitString n, 2^k * #(T.filter (fun xy =>
      project W xy.1 = project W xy.2)) ≤ #T := by
  induction k generalizing T with
  | zero => exact ⟨Fin.elim0,by rw [pow_zero,one_mul]; exact card_filter_le ..⟩
  | succ k ih =>
    obtain ⟨w,hw⟩ := split h
    let U := T.filter (fun xy => character w xy.1 = character w xy.2)
    obtain ⟨W,hW⟩ := ih (T := U) (fun xy hxy => h xy (mem_filter.mp hxy).1)
    refine ⟨Fin.cons w W,?_⟩
    rw [pow_succ',mul_assoc]
    apply le_trans _ hw
    apply Nat.mul_le_mul_left
    apply le_trans _ hW
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro xy hxy
    obtain ⟨ht,he⟩ := mem_filter.mp hxy
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨ht,?_⟩,?_⟩
    · simpa [project] using congrFun he 0
    funext i
    simpa [project] using congrFun he i.succ

def remaining (S : Finset (BitString n)) (W : Fin k → BitString n) :=
  (S.offDiag.filter (fun xy => project W xy.1 = project W xy.2)).image Prod.fst

theorem pack (S : Finset (BitString n)) (k : ℕ) :
    ∃ W : Fin k → BitString n, 2^k * #(remaining S W) ≤ #S * #S := by
  obtain ⟨W,hW⟩ := shrink (T := S.offDiag)
    (fun xy hxy => (mem_offDiag.mp hxy).2.2) k
  refine ⟨W,(Nat.mul_le_mul_left _ card_image_le).trans (hW.trans ?_)⟩
  rw [offDiag_card]
  omega

theorem projected (S : Finset (BitString n)) (h : #S * #S < 2^k) :
    ∃ W : Fin k → BitString n, Set.InjOn (project W) S := by
  obtain ⟨W,hW⟩ := pack S k
  refine ⟨W,fun x hx y hy he => ?_⟩
  by_contra hn
  have hh : 0 < #(remaining S W) := card_pos.mpr ⟨x,mem_image.mpr
    ⟨(x,y),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,hn⟩,he⟩,rfl⟩⟩
  exact h.not_ge ((Nat.le_mul_of_pos_right _ hh).trans hW)

theorem reduce (S : Finset (BitString n)) (h : 2 * #S ≤ 2^k) :
    ∃ W : Fin k → BitString n, 2 * #(remaining S W) ≤ #S := by
  obtain ⟨W,hW⟩ := pack S k
  refine ⟨W,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2^k)
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ hW).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h)

theorem assemble (S : Finset (BitString n)) (f : BooleanFunction n)
    (W : Fin k → BitString n) :
    ∃ b g : BooleanFunction k, ∀ r : BooleanFunction n,
      (∀ x ∈ remaining S W, r x = f x) →
      ∀ x ∈ S, (if b (project W x) then r x else g (project W x)) = f x := by
  let T := S \ remaining S W
  let b := fun u => decide (u ∉ T.image (project W))
  let g := fun u => decide (∃ y ∈ T, project W y = u ∧ f y = true)
  refine ⟨b,g,?_⟩
  intro r hr x hx
  split
  · rename_i hh
    apply hr
    by_contra hn
    have hu := mem_image_of_mem (project W) (mem_sdiff.mpr ⟨hx,hn⟩)
    exact (decide_eq_true_iff.mp hh) hu
  rename_i hh
  have hu : project W x ∈ T.image (project W) := by simpa [b] using hh
  have hi (y) (hy : y ∈ T) (he : project W y = project W x) : y = x := by
    by_contra hn
    exact (mem_sdiff.mp hy).2 (mem_image.mpr ⟨(y,x),mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨(mem_sdiff.mp hy).1,hx,hn⟩,he⟩,rfl⟩)
  apply Bool.eq_iff_iff.mpr
  rw [show g _ = true ↔ _ from decide_eq_true_iff]
  constructor
  · rintro ⟨y,hy,he,hf⟩
    rwa [← hi y hy he]
  intro hf
  obtain ⟨y,hy,he⟩ := mem_image.mp hu
  exact ⟨y,hy,he,by rw [hi y hy he,hf]⟩

end Coherent.Interpolation

end QGCT.Masking
