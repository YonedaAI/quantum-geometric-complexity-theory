module

public import QGCT.Consistency.Move

/-!
# Simultaneous control of the two positive corners

For each corner with one fixed first bit there are more than
half of the tag choices on which it has the color opposite to any
chosen negative word. A common tag then works for both positive
corners, while every negative necessarily has the same color.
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

variable {r h T : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {f : Word → Bool} {u v : BitString r} {i l : Name d}

namespace Window

variable {t : ℕ} {e : Bool}

open Cslib.Circuits Cslib.Circuits.Boolean Filter


def Large (f : Word → Bool) (m r : ℕ) :=
  ∃ q, 2^r ≤ 2*q ∧ Nonempty (Relay.Cloud f m q)

variable {i : ℕ} (S : Square r i j m)

def Square.positive (u : BitString r) (a : Bool) := S.word u a (a ^^ S.phase)

theorem Square.yes (u : BitString r) (a : Bool) :
    S.positive u a ∈ Prefix.sat.language :=
  (S.parity _ _ _).mpr (by simp)

def Square.errors (f : Word → Bool) (a e : Bool) :=
  univ.filter fun u => f (S.positive u a) = e

theorem Square.light (h : ¬ Large f m r) (hd : Dark f m e) (a : Bool) :
    2 * (S.errors f a e).card < 2^r := by
  by_contra! he
  obtain ⟨y,hy,hn,hh⟩ := hd
  let A := S.errors f a e
  let E : Fin A.card ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  refine h ⟨A.card,he,y,fun k => S.positive (E k).val a,hy,fun _ => S.length _ _ _,hn,
    fun _ => S.yes _ _,fun k => ?_,fun k l w h₁ h₂ => ?_⟩
  · exact (mem_filter.mp (E k).property).2.trans hh.symm
  exact E.injective (Subtype.ext (S.separated _ _ h₁ h₂))

theorem Square.avoid {a b e' : Bool} (h : ¬ Large f m r) (hd : Dark f m e)
    (hd' : Dark f m e') : ∃ u, f (S.positive u a) ≠ e ∧ f (S.positive u b) ≠ e' := by
  have h₁ := S.light h hd a
  have h₂ := S.light h hd' b
  have hn : ¬ univ ⊆ S.errors f a e ∪ S.errors f b e' := by
    intro hs
    have := (card_le_card hs).trans (card_union_le _ _)
    rw [card_univ,BitString.card] at this
    omega
  obtain ⟨u,_,hu⟩ := not_subset.mp hn
  exact ⟨u,by simpa [errors] using hu⟩

include S in
theorem Square.reads (h : ¬ Large f m r) : Reads f m i j := by
  let u₀ : BitString r := fun _ => false
  let w := S.word u₀ false (!S.phase)
  let b := f w
  have hd : Dark f m b := ⟨w,S.length _ _ _,fun hw => by
      have := (S.parity false (!S.phase) u₀).mp hw
      simp at this,rfl⟩
  have unique (x : Word) (hx : x.length = m) (hn : x ∉ Prefix.sat.language) : f x = b := by
    obtain ⟨u,h₁,h₂⟩ := S.avoid (a := false) (b := false) h hd (e' := f x) ⟨x,hx,hn,rfl⟩
    exact (show ∀ a b c : Bool, a ≠ b → a ≠ c → c = b by decide) _ _ _ h₁ h₂
  obtain ⟨u,h₁,h₂⟩ := S.avoid (a := false) (b := true) h hd hd
  have good (a : Bool) : f (S.positive u a) ≠ b := by cases a <;> assumption
  refine ⟨S.left u,S.mid u,S.right u,S.start u,S.gap u,S.stop u,(!S.phase ^^ b),
    fun a c => ?_⟩
  change f (S.word u a c) = _
  have he : f (S.word u a c) ≠ b ↔ (a ^^ c) = S.phase := by
    constructor
    · intro hn
      by_contra hy
      exact hn (unique _ (S.length _ _ _) (mt (S.parity a c u).mp hy))
    intro hp
    have hc : c = (a ^^ S.phase) := by rw [←hp]; simp
    rw [hc]
    exact good a
  exact (show ∀ a c v p b : Bool, (v ≠ b ↔ (a ^^ c) = p) →
    v = (a ^^ c ^^ (!p ^^ b)) by decide) _ _ _ _ _ he

end Window

end Locks

end QGCT.Consistency
