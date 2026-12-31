module

public import QGCT.Consistency.Decorate

/-!
# Neutral lengths for delimiter-coded SAT

A completed clause beginning with two complementary literals
is true under every assignment. Extending its tail by any number
of bits yields any odd length at least thirteen and thus all
lengths at least twenty-five by concatenation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Consistency.Frame

namespace Locks

variable {r h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {f : Word → Bool} {u v : BitString r} {i l : Name d}

namespace Window

variable {t : ℕ} {e : Bool}

open Cslib.Circuits Cslib.Circuits.Boolean Filter


def Blank (x : Word) := Plain x (fun _ => True)

theorem Blank.add (h : Blank x) (g : Blank y) : Blank (x ++ y) :=
  (Plain.append h g).congr (by simp)

theorem odd_blank (n : ℕ) : ∃ x : Word, x.length = 13+2*n ∧ Blank x := by
  let s := delimit [false,true] ++ delimit [] ++ List.replicate n false
  refine ⟨delimit s,?_,_,Closed.single _,fun τ => ?_⟩
  · simp only [length_delimit,s,List.length_append,List.length_cons,List.length_nil,
      List.length_replicate]
    omega
  have he : clause s = (0,true) :: (0,false) :: clause (List.replicate n false) := by
    rw [clause,show s = delimit [false,true] ++ (delimit [] ++ List.replicate n false) by
      simp [s,List.append_assoc],First.frame,First.frame,List.map_cons,List.map_cons]
    rfl
  rw [he]
  cases h : τ 0 <;> simp [Clause.eval,Literal.eval,h]

theorem blank (hm : 25 ≤ m) : ∃ x : Word, x.length = m ∧ Blank x := by
  obtain ⟨x,hx,h⟩ := odd_blank ((m-13)/2)
  by_cases he : m%2 = 1
  · exact ⟨x,by omega,h⟩
  obtain ⟨y,hy,g⟩ := odd_blank 0
  obtain ⟨z,hz,hz'⟩ := odd_blank ((m-26)/2)
  exact ⟨y ++ z,by rw [List.length_append]; omega,g.add hz'⟩

def fix (σ : Assignment) : Formula := [[(0,σ 0)],[(1,σ 1)],[(2,σ 2)],[(3,σ 3)]]

theorem fix_size (σ : Assignment) : (encCNF (fix σ)).length = 84 := by
  exact (show ∀ a b c d : Bool, (encCNF [[(0,a)],[(1,b)],[(2,c)],[(3,d)]]).length = 84
    by decide) _ _ _ _

theorem fixed (σ : Assignment) : Plain (encCNF (fix σ)) (fun τ => Agrees τ σ) := by
  refine ⟨_,Closed.canonical _,fun τ => ?_⟩
  simp [fix,CNF.eval,Clause.eval,Literal.eval]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩ i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> assumption
  exact fun h => ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)⟩

theorem tagged_fixed (σ : Assignment) (hm : 25+84+extent r ≤ m) :
    ∃ X : BitString r → Word, (∀ u, (X u).length = m) ∧ Tagged X (fun τ => Agrees τ σ) := by
  obtain ⟨x,hx,h⟩ := blank (m := m - 84 - extent r) (by omega)
  refine ⟨fun u => code u ++ (encCNF (fix σ) ++ x),fun u => ?_,
    ((Tagged.insert r).append ((fixed σ).append h)).congr (by simp)⟩
  rw [List.length_append,List.length_append,code_size,fix_size]
  omega

end Window

end Locks

end QGCT.Consistency
