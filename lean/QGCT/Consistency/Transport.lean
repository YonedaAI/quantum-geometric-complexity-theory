module

public import QGCT.Gap.FullPrograms

/-!
# Transport of a sensitive primary value

We work in the least closure of finite semantic gate sets.
Whenever a primary input can affect the output only through a
wire with one reader, that reader must still carry the original
input or its complement at every sensitive point. The choice of
sign is independent of the point.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Pruning

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Gap.Slices.Full

variable {n m k r : ℕ} {i j : Fin n} {s b : Bool} {A B : Finset (Fin n)}
  {u v f : Bit n} {x y : BitString n} {D : Finset (Node n)} {g h : Node n}


def Alters (i : Fin n) (x y : BitString n) :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def Active (f : Bit n) (i : Fin n) (x : BitString n) :=
  ∃ y, Alters i x y ∧ f x ≠ f y

def Signed (f : Bit n) (i : Fin n) (v : Bit n) :=
  ∃ e : Bool, ∀ x, Active f i x → v x = (x i ^^ e)

def Cross (f : Bit n) (i j : Fin n) :=
  ∀ e : Bool, ∃ x, Active f i x ∧ Active f j x ∧ (x i ^^ x j) = e

def Free (f : Bit n) (i j : Fin n) :=
  ∀ a b : Bool, ∃ x, Active f i x ∧ Active f j x ∧ x i = a ∧ x j = b

theorem Free.cross (h : Free f i j) : Cross f i j := by
  intro e
  obtain ⟨x,hi,hj,he,hb⟩ := h false e
  exact ⟨x,hi,hj,by simp [he,hb]⟩

theorem Cross.swap (h : Cross f i j) : Cross f j i := by
  intro e
  obtain ⟨x,hi,hj,hh⟩ := h e
  exact ⟨x,hj,hi,(Bool.xor_comm _ _).trans hh⟩

theorem Free.swap (h : Free f i j) : Free f j i := by
  intro a b
  obtain ⟨x,hi,hj,hh,he⟩ := h b a
  exact ⟨x,hj,hi,he,hh⟩

theorem Cross.distinct (h : Cross f i j) (hu : Signed f i u) (hv : Signed f j v) : u ≠ v := by
  rintro rfl
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  obtain ⟨x,hx,hy,he⟩ := h (!(a ^^ b))
  have hh := (ha _ hx).symm.trans (hb _ hy)
  exact (show ∀ a b p q : Bool, (p ^^ q) = !(a ^^ b) → (p ^^ a) ≠ (q ^^ b)
    by decide) _ _ _ _ he hh

theorem Free.not_arg (h : Free f i j) (hg : Signed f i g.out) (hv : Signed f j v) :
    v ∉ g.args := by
  intro hh
  obtain ⟨a,ha⟩ := hg
  obtain ⟨b,hb⟩ := hv
  rcases describe hh with rfl|⟨s,w,hw⟩
  · obtain ⟨x,hx,hy,hi,hj⟩ := h a b
    have hv : v x = false := by simp [hb _ hy,hj]
    have hh := ha _ hx
    simp [Node.out,inv,hv,hi] at hh
  obtain ⟨x,hx,hy,hi,hj⟩ := h ((!s) ^^ a) (s ^^ b)
  have hv : v x = s := by simp [hb _ hy,hj]
  have hh := ha _ hx
  simp [hw.2,join,hv,hi] at hh

theorem Signed.input (f : Bit n) (i : Fin n) : Signed f i (primary i) :=
  ⟨false,fun _ _ => by simp [primary]⟩

theorem Signed.changes (h : Signed f i v) (ha : Alters i x y) (he : f x ≠ f y) :
    v x ≠ v y := by
  obtain ⟨e,h⟩ := h
  have hb : Alters i y x := ⟨ha.1.symm,fun j hj => (ha.2 j hj).symm⟩
  rw [h x ⟨y,ha,he⟩,h y ⟨x,hb,he.symm⟩]
  exact (show ∀ a b e : Bool, a ≠ b → (a ^^ e) ≠ (b ^^ e) by decide) _ _ _ ha.1

theorem Signed.advance (h : Signed f i v) (hg : v ∈ g.args)
    (hh : ∀ x y, Alters i x y → f x ≠ f y → g.out x ≠ g.out y) : Signed f i g.out := by
  rcases describe hg with rfl|⟨s,u,hu⟩
  · obtain ⟨e,h⟩ := h
    refine ⟨!e,fun x hx => ?_⟩
    simp [Node.out,inv,h _ hx]
  have he (x) (hx : Active f i x) : g.out x = v x := by
    obtain ⟨y,hy,hxy⟩ := hx
    have hh := hh _ _ hy hxy
    rw [hu.2] at hh ⊢
    exact (show ∀ a b c d s : Bool, a ≠ b → op s a c ≠ op s b d → op s a c = a
      by decide) _ _ _ _ _ (h.changes hy hxy) hh
  obtain ⟨e,h⟩ := h
  exact ⟨e,fun x hx => (he x hx).trans (h x hx)⟩

end QGCT.Consistency.Pruning
