module

public import QGCT.Gap.TourTags
public import QGCT.Gap.CutPrice

/-!
# Removing gates that become available in a fixed pool

Transport a run by precomposition with any input map. Every
pool in the new run carries the same background W. Each of
the designated non-input wires maps into W. The net increase
in their number is saved in the transported computation.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Background

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {H : Pool n} {W : Pool m} {φ : BitString m → BitString n}
  {A B : Multiset (Pool n)}

open Tournament Voting

structure Release (φ : BitString m → BitString n) (H : Pool n) (W : Pool m) : Prop where
  inputs : coordinates φ ⊆ W
  available : ∀ f ∈ H, f ∘ φ ∈ W
  distinct : ∀ f ∈ H, f ∉ Cslib.Circuits.inputs n

def spent (H S : Pool n) := (tags (target H) S).card

def total (H : Pool n) (A : Multiset (Pool n)) := (A.map (spent H)).sum

@[simp] theorem total_single (H S : Pool n) : total H {S} = spent H S := by simp [total]

@[simp] theorem total_add (H : Pool n) (A B : Multiset (Pool n)) :
    total H (A+B) = total H A + total H B := by simp [total]

@[simp] theorem total_copies (H S : Pool n) (N : ℕ) :
    total H (N • {S}) = N * spent H S := by simp [total,Multiset.map_nsmul,Multiset.sum_nsmul]

@[simp] theorem spent_empty (H : Pool n) : spent H ∅ = 0 := by simp [spent,tags]

theorem spent_all (hh : H ⊆ S) : spent H S = Nat.card H := by
  have he : tags (target H) S = tags (target H) H := by
    ext f
    rw [mem_tags,mem_tags]
    exact ⟨fun ⟨g,_,hf,e⟩ => ⟨g,e ▸ hf,hf,e⟩,
      fun ⟨g,hg,hf,e⟩ => ⟨g,hh hg,hf,e⟩⟩
  rw [spent,he,target_full]

theorem spent_mono (H : Pool n) : Monotone (spent H) :=
  fun _ _ he => card_le_card (tags_mono _ he)

theorem spent_square (H S T : Pool n) :
    spent H (S ∪ T) + spent H (S ∩ T) ≤ spent H S + spent H T :=
  tags_square _ S T

namespace Release

variable (h : Release φ H W)

include h

theorem free : spent H (Cslib.Circuits.inputs n) = 0 := by
  rw [spent,tags_free (fun _ _ hf e => h.distinct _ e.1 (e.2.symm ▸ hf)),card_empty]

theorem erased (hf : f ∈ H) (S : Pool n) :
    transport φ W (insert f S) = transport φ W S := by
  simp only [transport,Set.image_insert_eq,Set.union_insert]
  exact Set.insert_eq_of_mem (Or.inl (h.available _ hf))

theorem step (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ j, v j ∈ S) :
    ∃ d, Run (rules m) {transport φ W S} {transport φ W (insert (applyGate o v) S)} d ∧
      d + spent H (insert (applyGate o v) S) ≤ 1 + spent H S := by
  by_cases hf : applyGate o v ∈ H
  · rw [h.erased hf]
    exact ⟨_,.refl _,by simpa [spent,Nat.add_comm] using target_step H S (applyGate o v)⟩
  have hm : Batch.gate S o v ∈ rules n := (mem_rules _).mpr
    (.inr (.inr (.inr ⟨S,o,v,hv,rfl⟩)))
  refine ⟨1,?_,Nat.add_le_add_left (target_saved hf) _⟩
  simpa only [Batch.gate,Multiset.map_singleton] using transport_move h.inputs _ hm

theorem move (u : Move (Pool n)) (hu : u ∈ rules n) :
    ∃ d, Run (rules m) (u.take.map (transport φ W)) (u.give.map (transport φ W)) d ∧
      d + total H u.give ≤ u.cost + total H u.take := by
  have he := transport_move h.inputs u hu
  rcases (mem_rules _).mp hu with rfl|⟨S,T,hs,rfl⟩|⟨S,T,rfl⟩|⟨S,o,v,hv,rfl⟩
  · exact ⟨_,he,by simp [seed,h.free]⟩
  · exact ⟨_,he,by simpa [Batch.discard] using spent_mono H hs⟩
  · exact ⟨_,he,by simpa only [exchange,total_add,total_single,Nat.zero_add] using spent_square H S T⟩
  simpa only [Batch.gate,Multiset.map_singleton,total_single] using h.step S o v hv

theorem run (hr : Run (rules n) A B c) :
    ∃ d, Run (rules m) (A.map (transport φ W)) (B.map (transport φ W)) d ∧
      d + total H B ≤ c + total H A := by
  induction hr with
  | refl => exact ⟨_,.refl _,le_rfl⟩
  | cons u hu Z _ ih =>
    obtain ⟨s,hs,he⟩ := ih
    obtain ⟨t,ht,hf⟩ := h.move u hu
    rw [Multiset.map_add] at hs ⊢
    rw [total_add] at he ⊢
    exact ⟨_,(ht.right _).trans hs,by omega⟩

theorem reserve {Z : Multiset (Pool n)} (hh : H ⊆ S)
    (hr : Run (rules n) (Z+N • {∅}) (Z+N • {S}) c) :
    ∃ (Y : Multiset (Pool m)) (d : ℕ), Y.card = Z.card ∧
      Run (rules m) (Y+N • {W}) (Y+N • {transport φ W S}) d ∧ d + N*Nat.card H ≤ c := by
  obtain ⟨d,hd,he⟩ := h.run hr
  have hw : transport φ W ∅ = W := by simp [transport]
  simp only [Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,hw] at hd
  simp only [total_add,total_copies,spent_empty,spent_all hh,Nat.mul_zero] at he
  exact ⟨_,d,Multiset.card_map _ _,hd,by omega⟩

end Release

end QGCT.Gap.Library.Background
