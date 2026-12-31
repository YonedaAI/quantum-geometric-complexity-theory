module

public import QGCT.Consistency.Master

/-!
# Simultaneous restriction to the entire SAT table

The suffix is the original unmodified binary word. Except for at
most 36 times the squared query count many inputs to the tag, one
common orientation of the preprocessing bit recovers the entire
table. The exceptional set is independent of the word.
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

namespace Master

variable {t : ℕ} {e : Bool}

def errors (f : Word → Bool) (m r : ℕ) (e : Bool) :=
  univ.filter fun u : BitString r => ∃ x : Word, x.length = m ∧
    x ∈ Prefix.sat.language ∧ f (stamp m u ++ x) = e

theorem lift (hr : r ≤ 2^m) (hd : Dark f (length m r) e) :
    Nonempty (Relay.Cloud f (length m r) (errors f m r e).card) := by
  obtain ⟨y,hy,hn,he⟩ := hd
  let A := errors f m r e
  have h (u : ↥A) : ∃ x : Word, x.length = m ∧
      x ∈ Prefix.sat.language ∧ f (stamp m u.val ++ x) = e := (mem_filter.mp u.property).2
  choose x hx hp hf using h
  let g : Fin A.card ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  refine ⟨y,fun i => stamp m (g i).val ++ x (g i),hy,fun _ => size _ hr (hx _),hn,
    fun _ => (transparent _ (hx _)).mpr (hp _),fun _ => (hf _).trans he.symm,?_⟩
  intro a b w ha hb
  exact g.injective (Subtype.ext (disjoint ha hb))

theorem bound (hr : r ≤ 2^m) (ha : AssistedAt f (length m r) t)
    (hd : Dark f (length m r) e) : (errors f m r e).card ≤ 36*t^2 := by
  obtain ⟨C⟩ := lift hr hd
  obtain ⟨Z,hZ,D,ht,hh⟩ := ha (f C.base)
  exact (C.energy D hh).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))

theorem unique (hm : 2 ≤ m) (hr : r ≤ 2^m) (ha : AssistedAt f (length m r) t)
    (ht : 72*t^2 < 2^r) (hd : Dark f (length m r) e)
    (hy : y.length = length m r) (hn : y ∉ Prefix.sat.language) : f y = e := by
  by_contra he
  obtain ⟨x,hx,hp⟩ := Relay.positive hm
  have hu : univ ⊆ errors f m r e ∪ errors f m r (f y) := by
    intro u _
    by_cases hh : f (stamp m u ++ x) = e
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,x,hx,hp,hh⟩))
    have h (a b c : Bool) : a ≠ b → c ≠ b → a = c := by
      cases a <;> cases b <;> cases c <;> decide
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,x,hx,hp,h _ _ _ hh he⟩))
  have h := (card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add (bound hr ha hd) (bound hr ha ⟨y,hy,hn,rfl⟩)))
  rw [card_univ,BitString.card] at h
  omega

def Recovers (f : Word → Bool) (m : ℕ) (u : BitString r) (e : Bool) :=
  ∀ x : Word, x.length = m → (x ∈ Prefix.sat.language ↔ f (stamp m u ++ x) ≠ e)

theorem many (hm : 2 ≤ m) (hr : r ≤ 2^m) (ha : AssistedAt f (length m r) t)
    (ht : 72*t^2 < 2^r) :
    ∃ e, (∀ y : Word, y.length = length m r → y ∉ Prefix.sat.language → f y = e) ∧
      ∃ E : Finset (BitString r), E.card ≤ 36*t^2 ∧ ∀ u ∉ E, Recovers f m u e := by
  let e := f (Relay.blank (length m r))
  have hd : Dark f (length m r) e := ⟨_,Relay.blank_length _,
    Relay.blank_no (by unfold length; omega),rfl⟩
  have hg {y : Word} := unique (y := y) hm hr ha ht hd
  refine ⟨e,fun _ hy hn => hg hy hn,errors f m r e,bound hr ha hd,?_⟩
  intro u hu x hx
  exact ⟨fun hs he => hu (mem_filter.mpr ⟨mem_univ _,x,hx,hs,he⟩),
    fun hn => of_not_not (fun h => hn (hg (size u hr hx) (mt (transparent _ hx).mp h)))⟩

theorem restriction (hm : 2 ≤ m) (hr : r ≤ 2^m) (ha : AssistedAt f (length m r) t)
    (ht : 72*t^2 < 2^r) : ∃ u : BitString r, ∃ e, Recovers f m u e := by
  obtain ⟨e,_,E,hE,h⟩ := many hm hr ha ht
  have hn : ¬univ ⊆ E := by
    intro hs
    have := card_le_card hs
    rw [card_univ,BitString.card] at this
    omega
  obtain ⟨u,_,hu⟩ := not_subset.mp hn
  exact ⟨u,e,h u hu⟩


end Master

end Locks

end QGCT.Consistency
