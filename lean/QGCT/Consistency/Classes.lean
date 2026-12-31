module

public import QGCT.Consistency.Clash
public import QGCT.Deletion.Robust

/-!
# Disjoint classes of executable conflicts

At each tag the answer may be an arbitrary function of the bit
reported by an independently chosen circuit. Every shorter-length
answer is unconstrained. The exceptional tags hit by an arbitrary
edit set are counted even if that set includes shorter words.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Fragment

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


variable {tag other : BitString r} {F G : Set Word} {E : Finset Word}

theorem unique (h : InClass tag x) (g : InClass other x) : tag = other := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,hv⟩ := g
  have he : locks tag = locks other := encCNF.injective
    (List.append_inj_left hv ((Locks.code_size tag).trans (Locks.code_size other).symm))
  obtain ⟨τ,_,ht⟩ := Window.extend tag dark
  have hh := (lock_values tag τ).mpr ht
  rw [he,lock_values] at hh
  exact funext fun i => (ht i).symm.trans (hh i)

def untouched (E : Finset Word) (tag : BitString r) :=
  ∀ x, InClass tag x → x ∉ E

def free (E : Finset Word) (r : ℕ) := univ.filter fun tag : BitString r => untouched E tag

theorem count (E : Finset Word) (r : ℕ) : 2^r ≤ (free E r).card + E.card := by
  let B := (free E r)ᶜ
  have h : ∀ tag ∈ B, ∃ x ∈ E, InClass tag x := by
    intro tag ht
    by_contra! hn
    exact (mem_compl.mp ht) (mem_filter.mpr
      ⟨mem_univ _,fun x hx he => hn x he hx⟩)
  choose! g hg hu using h
  have ht : B.card ≤ E.card := card_le_card_of_injOn g (fun _ ht => hg _ ht) (by
    intro u ha v hb he
    exact unique (hu _ ha) (he.symm ▸ hu _ hb))
  unfold B at ht
  rw [card_compl,BitString.card] at ht
  omega

def Limited (F : Set Word) (tag : BitString r) (n : ℕ) :=
  ∃ f : Word → Bool, Centered.excess (Master.language f) n < floor (n-extent r) ∧
    ∀ x y : Word, InClass tag x → InClass tag y → x.length = n → y.length = n →
      f x = f y → (x ∈ F ↔ y ∈ F)

theorem Limited.error (h : Limited F tag n) :
    ∃ x : Word, (Locks.code tag ++ x).length = n ∧ ¬Right F (Locks.code tag ++ x) := by
  obtain ⟨g,hg,h⟩ := h
  obtain ⟨x,y,hx,hy,hp,hn,he⟩ := mixed hg tag
  have hu := h _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ hx hy he
  by_cases hh : Right F (Locks.code tag ++ x)
  · exact ⟨y,hy,fun hr => hn (hr.mp (hu.mp (hh.mpr hp)))⟩
  exact ⟨x,hx,hh⟩

theorem Limited.failure (h : Limited F tag n) : ∃ x y z, Clash F tag n x y z := by
  obtain ⟨_,hx,he⟩ := h.error
  obtain ⟨x,y,z,hc,_⟩ := propagate hx.le he
  exact ⟨x,y,z,hc⟩

theorem limited (hf : Centered.excess (Master.language f) n < floor (n-extent r))
    (tag : BitString r) : Limited (Master.language f) tag n :=
  ⟨f,hf,fun _ _ _ _ _ _ he => iff_of_eq (congrArg (· = true) he)⟩

theorem disjoint (h : tag ≠ other) {u v w : Word} (hx : Clash F tag n x y z)
    (hy : Clash G other m u v w) :
    Disjoint ({x,y,z} : Finset Word) {u,v,w} := by
  apply disjoint_left.mpr
  intro i hi hj
  have h₁ : InClass tag i := by
    simp at hi
    rcases hi with rfl|rfl|rfl
    · exact hx.first
    · exact hx.second
    exact hx.third
  have h₂ : InClass other i := by
    simp at hj
    rcases hj with rfl|rfl|rfl
    · exact hy.first
    · exact hy.second
    exact hy.third
  exact h (unique h₁ h₂)

end QGCT.Consistency.Fragment
