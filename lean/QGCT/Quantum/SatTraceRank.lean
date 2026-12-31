module

public import QGCT.Quantum.SatTraceRectangles
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Certificate rank with independently chosen balanced partitions
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

variable {S T U : Block n k} {s t : Signs n k} {x y : BitString n}
    {X : Finset (BitString n)} {I : Type}

variable {K : Type} [Field K]

abbrev Table (n : ℕ) (K : Type) := Matrix (BitString n) (BitString n) K

/-- Each nonzero coefficient in a covered row certifies acceptance of
the mixed word. Only the induced submatrix on covered words is constrained. -/
def Certifies (p : Program signature n k) (S : Block n k) (M : Table n K)
    (X : Finset (BitString n)) :=
  ∀ x ∈ X, M x x ≠ 0 ∧ ∀ y ∈ X, M x y ≠ 0 → Accepts p (mix S (trace p y) (trace p x))

lemma diag_bound (M : Table n K) (h : ∀ x ∈ X, M x x ≠ 0)
    (h' : ∀ x ∈ X, ∀ y ∈ X, M x y ≠ 0 → x = y) : X.card ≤ M.rank := by
  have he : M.submatrix (Subtype.val : ↥X → _) (Subtype.val : ↥X → _) =
      Matrix.diagonal (fun i : ↥X => M i i) := by
    ext x y
    rw [Matrix.submatrix_apply,Matrix.diagonal_apply]
    split
    · subst y
      rfl
    · exact by_contra fun hn => ‹x ≠ y› (Subtype.ext (h' _ x.property _ y.property hn))
  have hr := M.rank_submatrix_le_of_finite_width (Subtype.val : ↥X → _) (Subtype.val : ↥X → _)
  rw [he,Matrix.rank_diagonal] at hr
  let f : ↥X → {i : ↥X // M i i ≠ 0} := fun i => ⟨i,h _ i.property⟩
  have hi : Function.Injective f := fun _ _ e => congrArg Subtype.val e
  exact (Fintype.card_coe _).symm.trans_le ((Fintype.card_le_of_injective f hi).trans hr)

/-- A rank-r table can certify at most r times a 2^-d fraction, with
arbitrary entries in any field and arbitrary values outside the covered submatrix. -/
theorem rank_bound (h : Overlap p) (b : Balanced d S) {M : Table n K}
    (hc : Certifies p S M X) : X.card ≤ 2^(n-d) * M.rank := by
  obtain ⟨T,hT,he⟩ := rigid h S
  have ht : d ≤ mass T := hT.elim (fun e => e.symm ▸ b.1) (fun e => e.symm ▸ b.2)
  let F := fun x : BitString n => fun i : ↥(primary T)ᶜ => x i
  have hu : Fintype.card (↥(primary T)ᶜ → Bool) ≤ 2^(n-d) := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,card_compl,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left ht n)
  refine le_trans ?_ (Nat.mul_le_mul_right _ hu)
  rw [card_eq_sum_card_fiberwise (f:=F) (t:=univ) (fun _ _ => mem_univ _),
    ← card_univ,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro a _
  refine diag_bound M (fun x hx => (hc x (mem_filter.mp hx).1).1) ?_
  intro x hx y hy hxy
  obtain ⟨hx,hax⟩ := mem_filter.mp hx
  obtain ⟨hy,hay⟩ := mem_filter.mp hy
  have hag := he y x ((hc _ hx).2 y hy hxy)
  funext i
  by_cases hi : i ∈ primary T
  · exact (hag _ (mem_primary.mp hi)).symm
  exact congrFun (hax.trans hay.symm) ⟨i,mem_compl.mpr hi⟩

/-- Different tables can use different partitions and arbitrary coefficients. -/
theorem rank_sum (h : Overlap p) (hd : d ≤ n) (J : Finset I)
    (X : I → Finset (BitString n)) (M : I → Table n K)
    (hb : ∀ j ∈ J, ∃ S, Balanced d S ∧ Certifies p S (M j) (X j))
    (hc : ∀ x, ∃ j ∈ J, x ∈ X j) :
    2^d ≤ ∑ j ∈ J, (M j).rank := by
  apply le_of_mul_le_mul_left _ (show 0 < 2^(n-d) by positivity)
  rw [← pow_add,Nat.sub_add_cancel hd,← words,← card_univ,mul_sum]
  have hs : univ ⊆ J.biUnion X := fun x _ => mem_biUnion.mpr (hc x)
  refine ((card_le_card hs).trans card_biUnion_le).trans ?_
  refine sum_le_sum fun i hi => ?_
  obtain ⟨_,b,r⟩ := hb i hi
  exact rank_bound h b r

end QGCT.Quantum.SatTrace
