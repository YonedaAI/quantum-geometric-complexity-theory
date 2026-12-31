module

public import QGCT.Secret.Parity

/-!
# Shares from a cover of the unqualified coalitions

Use one independent source bit for each blocking set B(t).
Every participant outside B(t) sees that bit. A coalition
misses some source bit exactly when it is contained in one
of the blocking sets. The secret is the parity of the bits.
-/

@[expose] public section

noncomputable section

namespace QGCT.Secret

open scoped Classical
open Cslib Finset

variable {α ι : Type*} {n j : ℕ}


def Cover (M : Set α → Prop) (B : ι → Set α) :=
  ∀ S, ¬ M S ↔ ∃ t, S ⊆ B t

namespace Cover

variable {M : Set α → Prop} {B : ι → Set α}

abbrev Reads (B : ι → Set α) (i : α) := {t : ι // i ∉ B t}

variable (p : ι ↪ Fin n) (l : ∀ i, Reads B i ↪ Fin j)

def share (i : α) (x : BitString n) : BitString j :=
  Function.extend (l i) (fun t => x (p t.val)) (fun _ => false)

theorem share_at (i : α) (x : BitString n) (t : Reads B i) :
    share p l i x (l i t) = x (p t.val) :=
  (l i).injective.extend_apply _ _ _

theorem fixed {i : α} {t : ι} (h : i ∈ B t) (x : BitString n) :
    share p l i (toggle (p t) x) = share p l i x := by
  have he : (fun u : Reads B i => toggle (p t) x (p u.val)) =
      fun u : Reads B i => x (p u.val) := by
    funext u
    exact toggle_ne (p.injective.ne (show u.val ≠ t from fun he => u.property (he.symm ▸ h))) _
  rw [share,share,he]

theorem seen (h : Cover M B) {S : Set α} (hs : M S) (t : ι) :
    ∃ i ∈ S, i ∉ B t := by
  by_contra! hn
  exact (h S).mpr ⟨t,hn⟩ hs

variable [Fintype ι]

def scheme (h : Cover M B) (he : ¬ M ∅) : Scheme M n j where
  secret := parity p
  reveal := share p l
  balance := by
    obtain ⟨t,_⟩ := (h ∅).mp he
    exact ⟨toggle (p t),parity_toggle p t⟩
  hidden S hs := by
    obtain ⟨t,ht⟩ := (h S).mp hs
    exact ⟨toggle (p t),fun x => ⟨parity_toggle p t x,fun i hi => fixed p l (ht hi) x⟩⟩
  visible S hs x y hx := by
    have he : (fun t => x (p t)) = fun t => y (p t) := by
      funext t
      obtain ⟨i,hi,ht⟩ := h.seen hs t
      have hh := congrFun (hx i hi) (l i ⟨t,ht⟩)
      rw [share_at,share_at] at hh
      exact hh
    unfold parity
    simp_rw [show ∀ t, x (p t) = y (p t) from congrFun he]

theorem exists_scheme (h : Cover M B) (he : ¬ M ∅) (hn : Fintype.card ι ≤ n)
    (hj : ∀ i, Fintype.card (Reads B i) ≤ j) : Nonempty (Scheme M n j) := by
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin n) by rwa [Fintype.card_fin])
  have hl (i) : Nonempty (Reads B i ↪ Fin j) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hj i)
  exact ⟨h.scheme p (fun i => Classical.choice (hl i)) he⟩

end Cover

end QGCT.Secret