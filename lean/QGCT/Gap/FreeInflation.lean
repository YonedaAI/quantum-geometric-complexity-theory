module

public import QGCT.Gap.FreeRetraction

/-!
# Essential extension by one bit

Replace one coordinate x by majority(x,y,z), with another old
coordinate y and one fresh input z. The section z=x preserves
the whole price spectrum. The slice z=¬y witnesses sensitivity
of x, and symmetry gives sensitivity of z.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

namespace Inflation

open FourCube

variable {n N : ℕ} (i j : Fin n)

def shrink (x : BitString (n+1)) : BitString n :=
  fun k => if k = i then med (x i.succ) (x j.succ) (x 0) else x k.succ

def expand (x : BitString n) : BitString (n+1) := Fin.cons (x i) x

theorem shrink_mono : Monotone (shrink i j) := by
  intro x y h k
  by_cases he : k = i
  · simp only [shrink,he,ite_true]
    exact Bool.le_iff_imp.mpr (med_mono _ _ _ _ _ _ (h _) (h _) (Bool.le_iff_imp.mp (h _)))
  simpa only [shrink,he,ite_false] using h k.succ

theorem shrink_dual (x : BitString (n+1)) :
    shrink i j (mirror x) = mirror (shrink i j x) := by
  funext k
  by_cases he : k = i
  · simp only [shrink,mirror,he,ite_true]
    cases x i.succ <;> cases x j.succ <;> cases x 0 <;> decide
  simp [shrink,mirror,he]

theorem expand_mono : Monotone (expand i) := by
  intro x y h k
  induction k using Fin.cases with
  | zero => exact h i
  | succ k => simpa [expand] using h k

theorem expand_dual (x : BitString n) :
    expand i (mirror x) = mirror (expand i x) := by
  funext k
  induction k using Fin.cases <;> simp [expand,mirror]

theorem shrink_expand (x : BitString n) : shrink i j (expand i x) = x := by
  funext k
  simp only [shrink,expand,Fin.cons_succ,Fin.cons_zero]
  split
  · subst k
    cases x i <;> cases x j <;> decide
  rfl

def mutualLift (f : BooleanFunction n) : Mutual f (f ∘ shrink i j) where
  left := ⟨_,shrink_mono i j,shrink_dual i j⟩
  right := ⟨_,expand_mono i,expand_dual i⟩
  first := rfl
  second := funext fun x => congrArg f (shrink_expand i j x)

theorem shrink_cons (a : Bool) (x : BitString n) :
    shrink i j (Fin.cons a x) = Function.update x i (med (x i) (x j) a) := by
  funext k
  by_cases h : k = i <;> simp [shrink,h]

theorem original (x : BitString n) : shrink i j (Fin.cons (!(x j)) x) = x := by
  rw [shrink_cons,show med (x i) (x j) (!(x j)) = x i by cases x i <;> cases x j <;> decide,
    Function.update_eq_self]

theorem fresh (h : i ≠ j) (x : BitString n) (a : Bool) :
    shrink i j (Fin.cons a (Function.update x i (!(x j)))) = Function.update x i a := by
  rw [shrink_cons,Function.update_self,Function.update_of_ne h.symm,Function.update_idem]
  have he : med (!(x j)) (x j) a = a := by cases x j <;> cases a <;> decide
  rw [he]

theorem preserve_pair (h : i ≠ j) (x : BitString n) (k : Fin n) :
    ∃ a : Bool, shrink i j (Fin.cons a x) = x ∧
      shrink i j (Fin.cons a (Function.update x k (!(x k)))) =
      Function.update x k (!(x k)) := by
  by_cases he : i = k
  · subst k
    refine ⟨!(x j),original i j x,?_⟩
    simpa only [Function.update_of_ne h.symm] using original i j (Function.update x i (!(x i)))
  refine ⟨x i,shrink_expand i j x,?_⟩
  simpa only [expand,Function.update_of_ne he] using
    shrink_expand i j (Function.update x k (!(x k)))

theorem essential {f : BooleanFunction n} (h : i ≠ j) (hf : UsesEveryBit f) :
    UsesEveryBit (f ∘ shrink i j) := by
  intro k
  induction k using Fin.cases with
  | zero =>
    obtain ⟨x,hx⟩ := hf i
    refine ⟨Fin.cons (x i) (Function.update x i (!(x j))),?_⟩
    simp only [Function.comp_apply,Fin.cons_zero,Fin.update_cons_zero,fresh i j h,
      Function.update_eq_self]
    exact hx
  | succ k =>
    obtain ⟨x,hx⟩ := hf k
    obtain ⟨a,h₁,h₂⟩ := preserve_pair i j h x k
    refine ⟨Fin.cons a x,?_⟩
    simp only [Function.comp_apply,Fin.cons_succ,← Fin.cons_update,h₁,h₂]
    exact hx

theorem extension {f : BooleanFunction n} (hn : 2 ≤ n) (hN : n ≤ N) (hf : UsesEveryBit f) :
    ∃ g : BooleanFunction N, UsesEveryBit g ∧ Nonempty (Mutual f g) := by
  induction N, hN using Nat.le_induction with
  | base =>
    let u : CubeMap n n := ⟨id,monotone_id,fun _ => rfl⟩
    exact ⟨f,hf,⟨u,u,rfl,rfl⟩⟩
  | succ N hN ih =>
    obtain ⟨g,hg,⟨r⟩⟩ := ih
    let a : Fin N := ⟨0,by omega⟩
    let b : Fin N := ⟨1,by omega⟩
    exact ⟨_,essential a b (by unfold a b; simp) hg,⟨r.trans (mutualLift a b g)⟩⟩

end Inflation

end QGCT.Gap.Slices
