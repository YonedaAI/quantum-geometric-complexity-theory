module

public import QGCT.Quantum.UniversalPadding

/-!
# Linear-cost program extensions with universally intersecting changes
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {n m k l d s : ℕ}
    {p : Program signature n k} {q : Program signature n l}
    {r : Program signature n m}
    {X Y Z : Type}

variable {F : X → Signal n} {G : Y → Signal n} {H : Z → Signal n}
    {a b : Signal n} {x y : BitString n}

/-- A common changed wire exists for every two distinct input pairs.
There is no relation required between the two pairs. -/
def Overlap (p : Program signature n k) :=
  ∀ x y u v : BitString n, x ≠ y → u ≠ v →
    ∃ w, p.trace interpretation x w ≠ p.trace interpretation y w ∧
      p.trace interpretation u w ≠ p.trace interpretation v w

lemma Produces.overlap (hp : Produces p F) (hi : Intersects F) : Overlap p := by
  intro x y u v hx hu
  obtain ⟨i,he,hf⟩ := hi x y u v hx hu
  obtain ⟨w,hw⟩ := hp i
  exact ⟨w,by rw [hw,hw];exact he,by rw [hw,hw];exact hf⟩

lemma Extends.overlap (e : Extends p q) (h : Overlap p) : Overlap q := by
  intro x y u v hx hu
  obtain ⟨w,h₁,h₂⟩ := h _ _ _ _ hx hu
  obtain ⟨t,ht⟩ := e.keep
    (show Available p (fun x => p.trace interpretation x w) from ⟨w,fun _ => rfl⟩)
  exact ⟨t,by rw [ht,ht];exact h₁,by rw [ht,ht];exact h₂⟩

def rate := 2*(198+4*8000^2*3*4)

lemma budget (hn : 0 < n) :
    198*Fintype.card (Fin (padded n)) + 4*Fintype.card
      (Fin (trials 8000 (Fintype.card (Space n)))) ≤ rate*n := by
  rw [space,Fintype.card_fin,Fintype.card_fin,trials,rate]
  have := padded_le hn
  omega

theorem extension [NeZero n] (p : Program signature n k) :
    ∃ l, ∃ q : Program signature n l, Extends p q ∧ l ≤ k+rate*n ∧ Overlap q := by
  have hn : 0 < n := NeZero.pos _
  have hw : 0 < Fintype.card (Space n) := by rw [space];have := padded_lt n;omega
  obtain ⟨G,hg,hd⟩ := encoder (originals n) (k:=level n) (Fintype.card_fin _)
  obtain ⟨z,hz⟩ := overlay (by decide : 0 < 8000) hw
  have hb := (hg.trans (build_check G z)).mono (budget hn)
  obtain ⟨l,q,e,hq,ha⟩ := hb p (available_raw p)
  have hi := overlap (G:=G) z hz (fun _ _ h => density hd h)
  exact ⟨l,q,e,hq,ha.overlap hi⟩


end QGCT.Quantum.Universal
