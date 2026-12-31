module

public import QGCT.Gap.DenRelabel

/-!
# Direct sums preserve the exactness spectra by intersection

The two disjoint input blocks allow simultaneous assignments
of arbitrary batch demands and price budgets. Equality with
the amortized optimum requires equality on both blocks.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Block

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m d b N a : ℕ} {F G : Family n} {H : Family m} {T : Triple n} {D : Pair n}

def direct (F : Family n) (H : Family m) : Family (n+m) :=
  embed (Fin.castAddEmb m) F ∪ embed (Fin.natAddEmb n) H

theorem separate (F : Family n) (H : Family m) :
    Apart (embed (Fin.castAddEmb m) F) (embed (Fin.natAddEmb n) H) := by
  rw [Apart,lift_active,lift_active,disjoint_left]
  intro D hd he
  obtain ⟨d,_,rfl⟩ := mem_map.mp hd
  obtain ⟨e,_,he⟩ := mem_map.mp he
  have hs : e.val.map (Fin.natAddEmb n) = d.val.map (Fin.castAddEmb m) := congrArg Subtype.val he
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < e.val.card by rw [e.property]; decide)
  have hk : Fin.natAddEmb n i ∈ d.val.map (Fin.castAddEmb m) := hs ▸ mem_map.mpr ⟨i,hi,rfl⟩
  obtain ⟨j,_,hj⟩ := mem_map.mp hk
  have := congrArg Fin.val hj
  simp at this
  omega

theorem card (F : Family n) (H : Family m) : (direct F H).card = F.card + H.card := by
  rw [direct,card_union_of_disjoint (separate F H).disjoint,card_embed,card_embed]

theorem batch (F : Family n) (H : Family m) (N : ℕ) :
    batchCost (outputs (direct F H)) N = batchCost (outputs F) N + batchCost (outputs H) N := by
  rw [direct,(separate F H).batch,lift_batch,lift_batch]

theorem ordinary (F : Family n) (H : Family m) :
    poolCost (outputs (direct F H)) = poolCost (outputs F) + poolCost (outputs H) := by
  simpa only [batchCost_one] using batch F H 1

theorem maximum (F : Family n) (H : Family m) :
    maximumPrice (outputs (direct F H)) = maximumPrice (outputs F) + maximumPrice (outputs H) := by
  rw [direct,(separate F H).maximum,lift_maximum,lift_maximum]

theorem pays : Pays (direct F H) b a ↔ ∃ l r, Pays F b l ∧ Pays H b r ∧ a ≤ l+r := by
  simp only [direct,(separate F H).pays,lift_pays]

theorem attains (hb : 0 < b) : Attains (direct F H) b ↔ Attains F b ∧ Attains H b := by
  rw [direct,(separate F H).attains hb,lift_attains _ hb,lift_attains _ hb]

def Efficient (F : Family n) (N : ℕ) :=
  (batchCost (outputs F) N : ℝ) = N * maximumPrice (outputs F)

theorem efficient : Efficient (direct F H) N ↔ Efficient F N ∧ Efficient H N := by
  unfold Efficient
  rw [batch,maximum,Nat.cast_add,mul_add]
  have hl := ((bounded_overhead (outputs F)).choose_spec N).1
  have hr := ((bounded_overhead (outputs H)).choose_spec N).1
  constructor
  · intro he
    exact ⟨by linarith,by linarith⟩
  rintro ⟨he,hf⟩
  rw [he,hf]

end QGCT.Gap.Cover.Block
