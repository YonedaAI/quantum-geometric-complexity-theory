module

public import QGCT.Quantum.ScopeBill

/-!
# The active variables and their first readers

Ordinary active inputs with large fanout are omitted from the local
argument. There are few of them. Every mask variable has fanout at most
two even without assuming that repeated occurrences are absent.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components

namespace QGCT.Quantum.Scope.Masking.Anchors

variable {n k : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {M : Masking C A} (Z : M.Anchors k)

def low (_Z : M.Anchors k) := (A \ M.S).filter fun i => C.outDeg (.input i) ≤ k

def high := (A \ M.S) \ Z.low

lemma low_disjoint : Disjoint Z.low M.S :=
  disjoint_left.mpr fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).2

lemma active_sub {H : Finset (Fin n)} (hH : H ⊆ Z.low) : M.S ∪ H ⊆ A :=
  union_subset M.sub fun _ h => (mem_sdiff.mp (mem_filter.mp (hH h)).1).1

lemma high_cost : k*Z.high.card ≤ 2*C.size := by
  calc
    _ = ∑ _ ∈ Z.high, k := by simp [mul_comm]
    _ ≤ ∑ i ∈ Z.high, C.outDeg (.input i) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      exact le_of_not_ge (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
    _ ≤ _ := (sum_le_sum_of_subset (subset_univ _)).trans (input_total C)

def ports (C : Circuit signature n 1) (w : Wire n C.size) :=
  univ.filter fun p : C.Slot => C.slotWire p = w

lemma port_mem {p : C.Slot} {w : Wire n C.size} (he : C.slotWire p = w) : p ∈ ports C w :=
  mem_filter.mpr ⟨mem_univ _,he⟩

lemma ports_card (C : Circuit signature n 1) (w : Wire n C.size) :
    (ports C w).card = C.outDeg w := C.outDeg_eq_card_filter w |>.symm

lemma marker_degree (i : ↥M.S) : C.outDeg (.input i.val) ≤ 2 := by
  rw [← ports_card]
  have h : ports C (.input i.val) ⊆ slots C {M.read.marker i} := by
    intro p hp
    exact (mem_slots _ _).mpr (mem_singleton.mpr (M.read.sole i p (mem_filter.mp hp).2))
  exact (card_le_card h).trans (by simpa using slots_card C {M.read.marker i})

lemma active_degree (hk : 2 ≤ k) {H : Finset (Fin n)} (hH : H ⊆ Z.low)
    {i : Fin n} (hi : i ∈ M.S ∪ H) : C.outDeg (.input i) ≤ k := by
  rcases mem_union.mp hi with hi | hi
  · exact (marker_degree ⟨i,hi⟩).trans hk
  exact (mem_filter.mp (hH hi)).2

def selected (i : Fin n) :=
  ((ports C (.input i)).filter fun p => p.1 ∈ Z.retained).image fun p => Z.owner p.1

lemma selects {i : Fin n} {p : C.Slot} (hp : p.1 ∈ Z.retained)
    (he : C.slotWire p = .input i) : Z.owner p.1 ∈ Z.selected i :=
  mem_image.mpr ⟨p,mem_filter.mpr ⟨port_mem he,hp⟩,rfl⟩

lemma selected_subset (i : Fin n) : Z.selected i ⊆ Z.roots := by
  intro r hr
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
  exact (Z.owner_spec _ (mem_filter.mp hp).2).2

lemma selected_card (i : Fin n) : (Z.selected i).card ≤ C.outDeg (.input i) :=
  card_image_le.trans ((card_filter_le _ _).trans (ports_card _ _).le)

end QGCT.Quantum.Scope.Masking.Anchors
