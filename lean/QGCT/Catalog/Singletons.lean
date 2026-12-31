module

public import QGCT.Catalog.Moves

/-!
# A linear-size simultaneous library of singleton indicators

A prefix test branches into two longer tests, retaining the earlier
gates. Even charging a separate negation on every branch gives fewer
than four gates per final truth-table row.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Moves

variable {Q : Family m} {B A S : Pool m} {D E : Set (BitString m)}
  {f g u v : BooleanFunction m}

def literal (p : Fin k → Fin m) (w : BitString k) : BooleanFunction m :=
  fun x => decide ((fun i => x (p i)) = w)

theorem literal_succ (p : Fin (k+1) → Fin m) (w : BitString (k+1)) :
    literal p w = fun x =>
      literal (fun i => p i.succ) (Fin.tail w) x && decide (x (p 0) = w 0) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [literal,decide_eq_true_eq,Bool.and_eq_true]
  constructor
  · intro h
    exact ⟨funext (fun i => congrFun h i.succ),congrFun h 0⟩
  rintro ⟨h₁,h₂⟩
  funext i
  exact Fin.cases h₂ (fun j => congrFun h₁ j) i

theorem prepare (p : Fin k → Fin m) :
    Synthesis interpretation (inputs m) (Set.range (literal p)) (4*2^k) := by
  induction k with
  | zero =>
    apply (Synthesis.const (n := m) (s := inputs m) true).mono Set.Subset.rfl _ (by decide)
    rintro _ ⟨w,rfl⟩
    exact Set.mem_singleton_iff.mpr (funext fun x =>
      decide_eq_true (funext fun i => Fin.elim0 i))
  | succ k ih =>
    let q : Fin k → Fin m := fun i => p i.succ
    let U := inputs (U := Bool) m ∪ Set.range (literal q)
    have hs (w : BitString (k+1)) : Synthesis interpretation U {literal p w} 2 := by
      have ht : Synthesis interpretation U {literal q (Fin.tail w)} 0 :=
        Synthesis.of_mem (Or.inr ⟨_,rfl⟩)
      have hi : Synthesis interpretation U {fun x => x (p 0)} 0 :=
        Synthesis.of_mem (Or.inl ⟨_,rfl⟩)
      have he : Synthesis interpretation U {fun x => decide (x (p 0) = w 0)} 1 := by
        cases hw : w 0
        · simpa [hw] using hi.not
        simpa [hw] using hi.mono Set.Subset.rfl Set.Subset.rfl (by decide : 0 ≤ 1)
      rw [literal_succ]
      exact ht.and he
    have hh := Synthesis.family (literal p) (fun _ => 2) hs
    apply ((ih q).trans hh).mono Set.Subset.rfl Set.Subset.rfl
    simp only [Finset.sum_const,Finset.card_univ,BitString,Fintype.card_fun,
      Fintype.card_bool,Fintype.card_fin,smul_eq_mul,Nat.pow_succ]
    omega

theorem singletons (m : ℕ) :
    Synthesis interpretation (inputs m)
      (Set.range fun x : BitString m => bit ({x} : Set (BitString m))) (4*2^m) := by
  convert prepare (m := m) (k := m) id using 2
  ext f
  simp [literal,bit]

end Moves

end QGCT.Catalog
