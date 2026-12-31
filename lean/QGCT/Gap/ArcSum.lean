module

public import QGCT.Gap.ArcRoot

/-!
# A common discount for insertions with no new joint change

Averaging over roots loses at least one unit in the numerator
on every unselected gate whose changes were all present in
one parent. The same conclusion holds for a constant gate.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Arc

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {i j : Fin m}

variable {A : Screen n m} {P : Family A}

open SimpleGraph
variable {G : SimpleGraph (Fin m)}

def Covered (A : Screen n m) (T : Pool n) (f : BooleanFunction n) :=
  A.active f = ∅ ∨ ∃ g ∈ T, A.active f ⊆ A.active g

namespace Rooted

variable (P : ∀ r, Rooted A S r)

def sumPrice : SubmodPrice n m where
  value T := ∑ r, (P r).price.value T
  mono _ _ he := sum_le_sum fun r _ => (P r).price.mono he
  free := by simp [SubmodPrice.free]
  submod T U := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun r _ => (P r).price.submod T U
  step T o v hv := by
    have hu := sum_le_sum (s:=univ) (fun r _ => (P r).price.step T o v hv)
    simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using hu

theorem sum_total : m * (Nat.card S + (m-1)) ≤ (sumPrice P).value S := by
  simpa only [sumPrice,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_sum (s:=univ) (fun r _ => (P r).total)

theorem discount (hm : Nonempty (Fin m)) (T : Pool n) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ T)
    (hf : applyGate o v ∉ S) (hh : Covered A T (applyGate o v)) :
    (sumPrice P).value (insert (applyGate o v) T) + 1 ≤ (sumPrice P).value T + m := by
  let f := applyGate o v
  have hfree : ∃ r, (P r).price.value (insert f T) ≤ (P r).price.value T := by
    rcases (A.active f).eq_empty_or_nonempty with he | ⟨r,hr⟩
    · obtain ⟨r⟩ := hm
      exact ⟨r,(P r).free T f hf (.inl he)⟩
    obtain ⟨g,hg,hu⟩ := hh.resolve_left (ne_empty_of_mem hr)
    exact ⟨r,(P r).free T f hf (.inr ⟨g,hg,hu,hr⟩)⟩
  obtain ⟨r,hr⟩ := hfree
  have hu := sum_le_sum (s:=univ.erase r) (fun i _ => (P i).price.step T o v hv)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ r),
    card_univ,Fintype.card_fin] at hu
  change (∑ i, (P i).price.value (insert f T)) + 1 ≤ (∑ i, (P i).price.value T) + m
  rw [← sum_erase_add _ _ (mem_univ r),← sum_erase_add univ (fun i => (P i).price.value T)
    (mem_univ r)]
  have := r.isLt
  unfold f at *
  omega

end Rooted

end QGCT.Gap.Library.Arc
