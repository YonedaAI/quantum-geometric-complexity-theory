module

public import QGCT.Catalog.PivotFrame

/-!
# Five active positions suffice to preserve two parity selectors

Every requested function or its complement meets all four joint
selector events, provided the active positions avoid at most five
chosen positions per request.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Pivot

variable {n : ℕ}

variable (e : Fin (n+1) ↪ Fin m) (hc : n^2 < 2^(m-(n+1)))

def axes (a z : Index n) : Finset (Fin m) :=
  {e 0,e a.1.succ,e a.2.succ,e z.1.succ,e z.2.succ}

theorem axes_size (a z : Index n) : (axes e a z).card ≤ 5 := by
  unfold axes
  apply le_trans (Finset.card_insert_le _ _)
  apply Nat.succ_le_succ
  apply le_trans (Finset.card_insert_le _ _)
  apply Nat.succ_le_succ
  apply le_trans (Finset.card_insert_le _ _)
  apply Nat.succ_le_succ
  apply le_trans (Finset.card_insert_le _ _)
  simp

theorem same_axes (a z : Index n) {x y : BitString m}
    (h : ∀ i ∈ axes e a z, x i = y i) :
    sel e a x = sel e a y ∧ sel e z x = sel e z y := by
  have hp := h (e 0) (by simp [axes])
  have ha := h (e a.1.succ) (by simp [axes])
  have hb := h (e a.2.succ) (by simp [axes])
  have hz := h (e z.1.succ) (by simp [axes])
  have hu := h (e z.2.succ) (by simp [axes])
  constructor <;> simp only [sel,raw,Single.pair,hp] <;>
    split_ifs <;> simp [extract,ha,hb,hz,hu]

def Robust (f : BooleanFunction m) :=
  ∀ U : Finset (Fin m), U.card ≤ 5 → ∀ w : BitString m,
    ∃ x : BitString m, (∀ u ∈ U, x u = w u) ∧ f x = true

theorem spread_of_robust {f : BooleanFunction m}
    (h : Robust f) : Deck.Spread (frame e hc) f := by
  intro a z hne b c
  obtain ⟨w,hb,hc',_⟩ := mix e hne b c (fun _ => false)
  obtain ⟨x,hx,hf⟩ := h _ (axes_size e a z) w
  obtain ⟨u,v⟩ := same_axes e a z hx
  exact ⟨x,u.trans hb,v.trans hc',hf⟩

theorem spread_of_avoiding {f : BooleanFunction m}
    {U : Finset (Fin m)} {w : BitString m} (ha : ∀ i, e i ∉ U)
    (h : ∀ x : BitString m, (∀ u ∈ U, x u = w u) → f x = false) :
    Deck.Spread (frame e hc) (fun x => !f x) := by
  intro a z hne b c
  obtain ⟨x,hx,hz,hw⟩ := mix e hne b c w
  have he : f x = false := h x (fun u hu => hw u (Finset.mem_compl.mpr (by
    intro ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ht
    exact ha i hu)))
  exact ⟨x,hx,hz,by simp [he]⟩

end Pivot

end QGCT.Catalog
