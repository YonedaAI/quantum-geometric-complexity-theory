module

public import QGCT.Consistency.Polarity

/-!
# A mixed preprocessing label for every verification tag

If even one tag separates all of its diagonal negatives from all
of its positive comparisons, the one-bit preprocessor has quadratic
sequential price. Otherwise every tag offers a positive instance
sharing its label with a negative instance.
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

variable {w : Word}

def Collision (f : Word → Bool) (w : Word) (d p : ℕ) :=
  ∃ i l j : Name d, i ≠ l ∧ f (entry w p i l) = f (entry w p j j)

theorem polarity (hd : 0 < d) (hn : ¬Collision f w d p) :
    ∃ e, Isolates f w p (univ : Finset (Name d)) e := by
  have hs : 1 < 2^d := Nat.one_lt_two_pow hd.ne'
  let i : Name d := ⟨0,by omega⟩
  let j : Name d := ⟨1,hs⟩
  have hij : i ≠ j := by simp [i,j]
  refine ⟨f (entry w p i i),?_,?_⟩
  · intro l _
    have h₁ : f (entry w p i j) ≠ f (entry w p l l) := fun he => hn ⟨i,j,l,hij,he⟩
    have h₂ : f (entry w p i j) ≠ f (entry w p i i) := fun he => hn ⟨i,j,i,hij,he⟩
    have h (a b c : Bool) : a ≠ b → a ≠ c → b = c := by
      cases a <;> cases b <;> cases c <;> decide
    exact h _ _ _ h₁ h₂
  intro a _ b _ he _
  exact of_not_not (fun hab => hn ⟨a,b,i,hab,he⟩)

theorem collision (hd : 0 < d) (he : w.length + span d p = m)
    (hb : price {w | f w = true} m < 8*(d*(d-1))) : Collision f w d p := by
  by_contra hn
  obtain ⟨_,H⟩ := polarity hd hn
  exact hb.not_ge (H.expensive he (by simp [Name]))

def Matched (f : Word → Bool) (u : BitString r) (m : ℕ) :=
  ∃ x y : Word, (code u ++ x).length = m ∧ (code u ++ y).length = m ∧
    code u ++ x ∈ Prefix.sat.language ∧ code u ++ y ∉ Prefix.sat.language ∧
    f (code u ++ x) = f (code u ++ y)

theorem matched (hd : r.size+3 ≤ d) (he : extent r+80+span d p = m)
    (hb : price {w | f w = true} m < 8*(d*(d-1))) (u : BitString r) :
    Matched f u m := by
  have ha : (code u ++ top).length + span d p = m := by
    rw [List.length_append,code_size,top_size,he]
  obtain ⟨i,l,j,hne,heq⟩ := collision (by omega : 0 < d) ha hb
  have hs (i l : Name d) :
      code u ++ entry top p i l = entry (code u ++ top) p i l := by simp [entry,List.append_assoc]
  exact ⟨entry top p i l,entry top p j j,
    by rw [hs,span_locked,he],by rw [hs,span_locked,he],
    by rw [hs]; exact (compared u hd p i l).mpr hne,
    by rw [hs]; exact fun h => (compared u hd p j j).mp h rfl,
    by rw [hs,hs]; exact heq⟩

theorem all_tags (hm : extent r + 16*r.size + 331 ≤ m)
    (hb : 32*price {w | f w = true} m < (m-extent r-299)^2) (u : BitString r) :
    Matched f u m := by
  obtain ⟨d,p,hs⟩ := Frame.every_length (show 315 ≤ m-extent r by omega)
  have hd := hs.dense
  have he := hs.placed
  have hh := hs.threshold (c := 0) (by simpa using hb :
    32*price {w | f w = true} m < (m-extent r-299-16*0)^2)
  exact matched (d := d) (p := p) (by omega) (by omega) (by simpa using hh.2) u


end Locks

end QGCT.Consistency
