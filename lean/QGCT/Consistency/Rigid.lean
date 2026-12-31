module

public import QGCT.Consistency.FullInput

/-!
# A good label on every continuation at once

The representatives of a mixed label may have unrelated suffixes.
Consequently the exceptional tags have a joint bound over all
continuations, including continuations that use the prefix variables.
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

variable {t : ℕ} {e : Bool}

def Dark (f : Word → Bool) (m : ℕ) (e : Bool) :=
  ∃ y : Word, y.length = m ∧ y ∉ Prefix.sat.language ∧ f y = e

def bad (f : Word → Bool) (m r : ℕ) (e : Bool) :=
  univ.filter fun u : BitString r => ∃ x : Word, (code u ++ x).length = m ∧
    code u ++ x ∈ Prefix.sat.language ∧ f (code u ++ x) = e

theorem cloud_bad (hd : Dark f m e) (r : ℕ) :
    Nonempty (Relay.Cloud f m (bad f m r e).card) := by
  obtain ⟨y,hy,hn,he⟩ := hd
  let A := bad f m r e
  have h (u : ↥A) : ∃ x : Word, (code u.val ++ x).length = m ∧
      code u.val ++ x ∈ Prefix.sat.language ∧ f (code u.val ++ x) = e :=
    (mem_filter.mp u.property).2
  choose x hx hp hf using h
  let g : Fin A.card ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  refine ⟨y,fun i => code (g i).val ++ x (g i),hy,fun _ => hx _,hn,fun _ => hp _,
    fun _ => (hf _).trans he.symm,?_⟩
  intro a b w ha hb
  exact g.injective (Subtype.ext (orthogonal ha hb))

theorem bad_bound (ha : AssistedAt f m t) (hd : Dark f m e) (r : ℕ) :
    (bad f m r e).card ≤ 36*t^2 := by
  obtain ⟨C⟩ := cloud_bad hd r
  obtain ⟨Z,hZ,D,ht,hh⟩ := ha (f C.base)
  exact (C.energy D hh).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))

def Populated (m r : ℕ) := ∀ u : BitString r, ∃ x : Word,
    (code u ++ x).length = m ∧ code u ++ x ∈ Prefix.sat.language

theorem either (f : Word → Bool) (hp : Populated m r) :
    2^r ≤ (bad f m r false).card + (bad f m r true).card := by
  have hs : univ ⊆ bad f m r false ∪ bad f m r true := by
    intro u _
    obtain ⟨x,hl,hx⟩ := hp u
    rw [mem_union]
    cases he : f (code u ++ x)
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,x,hl,hx,he⟩)
    exact Or.inr (mem_filter.mpr ⟨mem_univ _,x,hl,hx,he⟩)
  simpa only [card_univ,BitString.card] using (card_le_card hs).trans (card_union_le _ _)

theorem sole (ha : AssistedAt f m t) (hp : Populated m r) (ht : 72*t^2 < 2^r) :
    ¬(Dark f m false ∧ Dark f m true) := by
  rintro ⟨h₀,h₁⟩
  have := either f hp
  have := bad_bound ha h₀ r
  have := bad_bound ha h₁ r
  omega

theorem rigidity (ha : AssistedAt f m t) (hp : Populated m r) (ht : 72*t^2 < 2^r)
    (hd : Dark f m e) :
    (∀ y : Word, y.length = m → y ∉ Prefix.sat.language → f y = e) ∧
      ∃ E : Finset (BitString r), E.card ≤ 36*t^2 ∧ ∀ u ∉ E, ∀ x : Word,
        (code u ++ x).length = m → (f (code u ++ x) ≠ e ↔ code u ++ x ∈ Prefix.sat.language) := by
  have hy (y : Word) (hl : y.length = m) (hn : y ∉ Prefix.sat.language) : f y = e := by
    have hh : Dark f m (f y) := ⟨y,hl,hn,rfl⟩
    have hs := sole ha hp ht
    cases he : f y <;> rw [he] at hh <;> cases e <;> tauto
  refine ⟨hy,bad f m r e,bad_bound ha hd r,?_⟩
  intro u hu x hx
  exact ⟨fun hn => of_not_not (fun h => hn (hy _ hx h)),
    fun hs he => hu (mem_filter.mpr ⟨mem_univ _,x,hx,hs,he⟩)⟩


end Locks

end QGCT.Consistency
