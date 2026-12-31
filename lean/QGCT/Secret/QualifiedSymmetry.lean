module

public import QGCT.Secret.Qualified

/-!
# A simultaneous permutation for a hidden coalition

In each generating set select an absent member. Flip the
secret and the fresh bit of the selected member when that
member is not the pivot. A visible pivot sees two cancelling
changes. Every other visible participant keeps its bit.
-/

@[expose] public section

noncomputable section

namespace QGCT.Secret

open scoped Classical
open Cslib Finset

variable {α ι : Type*} {n j : ℕ}


namespace Qualified

variable {M : Set α → Prop} {T : ι → Set α}

variable {p : Pivots T} (a : Index p ↪ Fin n) (e : ι → α)


def mark (e : ι → α) : Index p → Bool
  | none => true
  | some ⟨t,i⟩ => decide (i.val = e t)

def mask (a : Index p ↪ Fin n) (e : ι → α) : BitString n :=
  Function.extend a (mark e) (fun _ => false)

theorem mask_at (t : Index p) : mask a e (a t) = mark e t :=
  a.injective.extend_apply _ _ _

def change (a : Index p ↪ Fin n) (e : ι → α) : Equiv.Perm (BitString n) where
  toFun x k := x k ^^ mask a e k
  invFun x k := x k ^^ mask a e k
  left_inv x := by funext k; simp
  right_inv x := by funext k; simp

theorem flip (x : BitString n) : change a e x (a none) = !(x (a none)) := by
  change (x (a none) ^^ mask a e (a none)) = _
  rw [mask_at,mark]
  simp

theorem pad_at (t : ι) (i : Extra p t) (x : BitString n) :
    change a e x (pads a t i) = (x (pads a t i) ^^ decide (i.val = e t)) := by
  change (x (pads a t i) ^^ mask a e (a (some ⟨t,i⟩))) = _
  rw [mask_at,mark]

variable [Fintype α]

theorem parity_flip {t : ι} (i : Extra p t) (hi : i.val = e t) (x : BitString n) :
    parity (pads a t) (change a e x) = !(parity (pads a t) x) := by
  have hh (u : Extra p t) :
      change a e x (pads a t u) = toggle (pads a t i) x (pads a t u) := by
    rw [pad_at]
    by_cases hu : u = i
    · subst u
      simp [hi]
    have hn : u.val ≠ e t := fun he => hu (Subtype.ext (he.trans hi.symm))
    rw [toggle_ne ((pads a t).injective.ne hu)]
    simp [hn]
  rw [← parity_toggle _ i]
  unfold parity
  simp_rw [hh]

theorem piece_fixed (hm : ∀ t, e t ∈ T t) (t : ι) (i : α) (h : i ∈ T t)
    (hi : i ≠ e t) (x : BitString n) : piece a t i h (change a e x) = piece a t i h x := by
  by_cases he : i = p.root t
  · have hp : e t ≠ p.root t := fun hh => hi (he.trans hh.symm)
    have hs := parity_flip a e (t:=t) ⟨e t,hm t,hp⟩ rfl x
    simp [piece,he,flip,hs]
  simp [piece,he,pad_at,hi]

end Qualified

end QGCT.Secret