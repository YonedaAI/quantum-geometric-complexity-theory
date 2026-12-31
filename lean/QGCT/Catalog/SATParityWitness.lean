module

public import QGCT.Catalog.SATParity

/-!
# Exact SAT semantics of the parity panels

The cumulative parities give an explicit satisfying assignment on
each positive entry. Names zero and one are reserved for arbitrary
positive padding.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Parity

open Matrix

def assign (x y : BitString d) (a : ℕ) : Bool :=
  if hi : ∃ i, parity d i = a then partialParity x y hi.choose
  else if hj : ∃ i : Fin d, data d i.val = a then y hj.choose else true

@[simp] theorem at_parity (x y : BitString d) (i : ℕ) :
    assign x y (parity d i) = partialParity x y i := by
  unfold assign
  split
  · rename_i h
    have hi : Function.Injective (parity d) := by intro a b h; unfold parity at h; omega
    exact congrArg _ (hi h.choose_spec)
  rename_i h
  exact False.elim (h ⟨i,rfl⟩)

@[simp] theorem at_data (x y : BitString d) (i : Fin d) :
    assign x y (data d i.val) = y i := by
  unfold assign
  split
  · rename_i h
    obtain ⟨j,hj⟩ := h
    unfold data parity at hj
    omega
  split
  · rename_i h
    have hi : Function.Injective (data d) := by intro a b h; unfold data at h; omega
    exact congrArg y (Fin.ext (hi h.choose_spec))
  rename_i h
  exact False.elim (h ⟨i,rfl⟩)

theorem at_small (x y : BitString d) {i : ℕ} (hi : i ≤ 1) :
    assign x y i = true := by
  have hu := gap d
  have hp : ¬∃ j, parity d j = i := by unfold parity; push Not; intro j; omega
  have hf : ¬∃ j : Fin d, data d j.val = i := by unfold data; push Not; intro j; omega
  simp [assign,hp,hf]

theorem sufficient (x y : BitString d) (h : x ⬝ᵥ y = true) :
    CNF.eval (assign x y) (chain x) = true ∧ CNF.eval (assign x y) (entries y) = true := by
  simp only [chain,entries,CNF.eval_append,Bool.and_eq_true_iff,eval_atom,eval_series,eval_link,
    at_parity,at_data,init,last,h]
  exact ⟨⟨⟨trivial,next x y⟩,trivial⟩,fun _ => trivial⟩

end Parity

end QGCT.Catalog.Split
