module

public import QGCT.Gap.PairRigidTable
public import QGCT.Gap.PairStable

/-!
# A two-input mask is local to a single block

Fixing two robust inputs in different blocks never erases
another input. A rejected background realizes both settings
away from the test block. Within that block at most one
robust input has been fixed.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {I : Type} {e : I × Vertex ≃ Fin n} {i a b u v : I × Slot} {α β γ δ : Bool}

def idx (e : I × Vertex ≃ Fin n) (i : I × Slot) := e (i.1,i.2.castSucc)

theorem unselected (k : Slot) : k.castSucc ≠ (6 : Vertex) := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem background (e : I × Vertex ≃ Fin n) (h : a.1 ≠ b.1) (α β : Bool) :
    ∃ s, combined e.toEmbedding s = false ∧ s (idx e a) = α ∧ s (idx e b) = β := by
  have hn : idx e a ≠ idx e b := fun he => h (congrArg (fun w : I × Vertex => w.1) (e.injective he))
  have hr := combined_reads e.toEmbedding
  cases α <;> cases β
  · exact ⟨_,combined_zero _,rfl,rfl⟩
  · exact ⟨point (idx e b),hr.point _,by simp [point,hn],by simp [point]⟩
  · exact ⟨point (idx e a),hr.point _,by simp [point],by simp [point,hn.symm]⟩
  have hh := hr.pair (a.1,a.2.castSucc) (b.1,b.2.castSucc)
  exact ⟨line (idx e a) (idx e b),Bool.eq_false_iff.mpr (fun he => h (hh.mp he).1),
    by simp [line],by simp [line]⟩

def At (i a : I × Slot) (α : Bool) (x y : Row) :=
  a.1 = i.1 → x a.2.castSucc = α ∧ y a.2.castSucc = α

theorem allowed (hia : idx e i ≠ idx e a) (hib : idx e i ≠ idx e b)
    (hab : a.1 ≠ b.1) (α β : Bool) :
    ∃ x y : Row, seven x ≠ seven y ∧ (∀ l, x l ≠ y l → l = i.2.castSucc) ∧
      At i a α x y ∧ At i b β x y := by
  have hn (a : I × Slot) (h : idx e i ≠ idx e a) (he : a.1 = i.1) :
      i.2.castSucc ≠ a.2.castSucc := fun hh => h (by simp [idx,he,hh])
  by_cases ha : a.1 = i.1
  · obtain ⟨x,y,hx,hy,h₁,h₂⟩ := seven_stable _ (unselected a.2) _ (hn a hia ha) α
    exact ⟨x,y,hx,hy,fun _ => ⟨h₁,h₂⟩,fun h => (hab (ha.trans h.symm)).elim⟩
  by_cases hb : b.1 = i.1
  · obtain ⟨x,y,hx,hy,h₁,h₂⟩ := seven_stable _ (unselected b.2) _ (hn b hib hb) β
    exact ⟨x,y,hx,hy,fun h => (ha h).elim,fun _ => ⟨h₁,h₂⟩⟩
  obtain ⟨w,hw,_⟩ := escaping_neighbor i.2.castSucc i.2.castSucc
  refine ⟨pair i.2.castSucc w,unit w,?_,?_,fun h => (ha h).elim,fun h => (hb h).elim⟩
  · unfold Edge at hw
    rw [seven_unit,hw]
    decide
  intro l hl
  by_contra hn
  exact hl (by simp [pair,unit,hn])

theorem At.paint_eq {x y : Row} {s : BitString n} (h : At i a α x y) (hs : s (idx e a) = α) :
    paint e i.1 x s (idx e a) = α ∧ paint e i.1 y s (idx e a) = α := by
  unfold idx at hs ⊢
  by_cases he : a.1 = i.1
  · simpa only [paint_apply,ite_eq_left he] using h he
  simp [he,hs]

theorem locate (hia : idx e i ≠ idx e a) (hib : idx e i ≠ idx e b)
    (h : Mute (combined e.toEmbedding) (idx e i) (idx e a) α (idx e b) β) : a.1 = b.1 := by
  by_contra hn
  obtain ⟨s,hs,ha,hb⟩ := background e hn α β
  obtain ⟨x,y,hx,hy,h₁,h₂⟩ := allowed hia hib hn α β
  obtain ⟨h₃,h₄⟩ := paint_witness hs i.1 hx hy
  obtain ⟨h₅,h₆⟩ := h₁.paint_eq ha
  obtain ⟨h₇,h₈⟩ := h₂.paint_eq hb
  exact h₃ (h _ _ h₄ h₅ h₆ h₇ h₈)

theorem pull (x : I) {i a b : Slot}
    (h : Mute (combined e.toEmbedding) (e (x,i.castSucc))
      (e (x,a.castSucc)) α (e (x,b.castSucc)) β) :
    Mute seven i.castSucc a.castSucc α b.castSucc β := by
  intro s t hh ha ht hb hu
  by_contra hn
  obtain ⟨h₁,h₂⟩ := paint_witness (e:=e) (combined_zero _) x hn hh
  exact h₁ (h _ _ h₂ (by simp [ha]) (by simp [ht]) (by simp [hb]) (by simp [hu]))

theorem localized_masks (hi : 3 ≤ i.2.val)
    (h : Masks (combined e.toEmbedding) (idx e i) (idx e a) (idx e u)
      (idx e b) (idx e v) α β γ δ) : False := by
  obtain ⟨η,hη⟩ := h.left
  have h₁ := locate h.iu.symm h.au.symm hη
  have h₂ := locate h.ia h.ib h.ab_mask
  have h₃ := locate h.iu h.ib h.ub_mask
  have h₄ := locate h.ia h.iv h.av_mask
  obtain ⟨x,i⟩ := i
  obtain ⟨y,a⟩ := a
  obtain ⟨z,u⟩ := u
  obtain ⟨t,b⟩ := b
  obtain ⟨r,v⟩ := v
  change x = y at h₁
  change y = t at h₂
  change z = t at h₃
  change y = r at h₄
  subst y t z r
  have hn (j k : Slot) (he : idx e (x,j) ≠ idx e (x,k)) :
      j.castSucc ≠ k.castSucc := fun hh => he (by simp [idx,hh])
  obtain ⟨ξ,hξ⟩ := h.right
  exact no_selector (i:=i) (a:=a) (b:=b) (u:=u) (v:=v)
    (α:=α) (β:=β) (γ:=γ) (δ:=δ) hi
    ⟨hn _ _ h.ia,hn _ _ h.ib,hn _ _ h.iu,hn _ _ h.iv,hn _ _ h.au,hn _ _ h.av,
      hn _ _ h.bu,hn _ _ h.bv,hn _ _ h.uv,
      pull x h.ab_mask,pull x h.av_mask,pull x h.ub_mask,pull x h.uv_mask,
      ⟨_,pull x hη⟩,⟨_,pull x hξ⟩⟩

end QGCT.Gap.PairTests
