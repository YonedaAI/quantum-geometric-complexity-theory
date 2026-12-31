module

public import QGCT.Quantum.ScopeActivity

/-!
# Contexts for local restrictions

Each input selects the pieces containing its immediate readers.
Prescribe raw inputs of these pieces and the controlling values of
masks reachable through discarded gates from any of their interiors.
An outgoing wire at a root is charged only when first entering it.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components

namespace QGCT.Quantum.Scope.Masking.Anchors

variable {n k : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {M : Masking C A} (Z : M.Anchors k)

variable {i : Fin n} {p : C.Slot} {g r : Fin C.size}

def raw (i : Fin n) (r : Fin C.size) :=
  (slots C (Z.bucket r)).image fun p => Wire.elim id (fun _ => i) (C.slotWire p)

def interior (r : Fin C.size) :=
  ((Z.bucket r).erase r).biUnion fun g => ports C (.gate g)

def starting (i : Fin n) := ports C (.input i) ∪ (Z.selected i).biUnion Z.interior

def vicinity (i : Fin n) := (Z.starting i).biUnion fun p =>
  if p.1 ∈ Z.discarded then M.reach p.1 else {p}

def context (i : Fin n) :=
  (Z.selected i).biUnion (Z.raw i) ∪ M.watches (Z.vicinity i)

def master (M : Masking C A) (z : BitString n) (i : Fin n) :=
  if i ∈ M.S then M.read.setting i else z i

lemma raw_context {j : Fin n} (hr : r ∈ Z.selected i)
    (hp : p.1 ∈ Z.bucket r) (he : C.slotWire p = .input j) : j ∈ Z.context i :=
  mem_union_left _ (mem_biUnion.mpr ⟨r,hr,mem_image.mpr
    ⟨p,(mem_slots _ _).mpr hp,by simp [he]⟩⟩)

lemma interior_start (ht : g ∈ Z.retained) (hr : g ∉ Z.roots)
    (hs : Z.owner g ∈ Z.selected i) (he : C.slotWire p = .gate g) : p ∈ Z.starting i := by
  have hn : g ≠ Z.owner g := ne_of_mem_of_not_mem (Z.selected_subset i hs) hr |>.symm
  exact mem_union_right _ (mem_biUnion.mpr ⟨_,hs,mem_biUnion.mpr
    ⟨g,mem_erase.mpr ⟨hn,mem_filter.mpr ⟨ht,rfl⟩⟩,port_mem he⟩⟩)

lemma direct_start (he : C.slotWire p = .input i) : p ∈ Z.starting i :=
  mem_union_left _ (port_mem he)

lemma enters_discarded (hp : p ∈ Z.starting i) (ht : p.1 ∈ Z.discarded) :
    M.reach p.1 ⊆ Z.vicinity i := by
  intro q hq
  exact mem_biUnion.mpr ⟨p,hp,by rw [ite_eq_left ht];exact hq⟩

lemma enters_retained (hp : p ∈ Z.starting i) (ht : p.1 ∈ Z.retained) :
    p ∈ Z.vicinity i := by
  exact mem_biUnion.mpr ⟨p,hp,by simp [discarded,ht]⟩

def scale (k : ℕ) := k*(2*(2*k+1)) + (k+k*(2*k))*(k*k)

lemma scale_le (k : ℕ) : k*k ≤ scale k := by
  unfold scale
  exact (Nat.mul_le_mul_left k (by omega : k ≤ 2*(2*k+1))).trans (Nat.le_add_right _ _)

lemma union_cost {α β : Type*} [DecidableEq β] {S : Finset α} {v : α → Finset β}
    {b : ℕ} (h : ∀ i ∈ S, (v i).card ≤ b) : (S.biUnion v).card ≤ S.card*b := by
  refine card_biUnion_le.trans ?_
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum h

lemma interior_card (hr : r ∈ Z.roots) : (Z.interior r).card ≤ 2*k := by
  refine card_biUnion_le.trans ?_
  simp_rw [ports_card]
  exact (Z.bucket_size hr).2

lemma context_card (hk : 2 ≤ k) (hi : C.outDeg (.input i) ≤ k) :
    (Z.context i).card ≤ scale k := by
  have hs := (Z.selected_card i).trans hi
  have h₁ : (Z.starting i).card ≤ k+k*(2*k) := by
    refine (card_union_le _ _).trans (Nat.add_le_add ((ports_card _ _).le.trans hi) ?_)
    exact (union_cost fun r hr => Z.interior_card (Z.selected_subset i hr)).trans
      (Nat.mul_le_mul_right _ hs)
  have h₂ : (Z.vicinity i).card ≤ (k+k*(2*k))*(k*k) := by
    refine (union_cost ?_).trans (Nat.mul_le_mul_right _ h₁)
    intro p _
    split
    · exact (Z.sparse _ (mem_compl.mp (by assumption))).le
    simp only [card_singleton]
    exact Nat.mul_pos (by omega) (by omega)
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ((M.watches_card _).trans h₂))
  refine (union_cost ?_).trans (Nat.mul_le_mul_right _ hs)
  intro r hr
  exact card_image_le.trans ((slots_card _ _).trans
    (Nat.mul_le_mul_left _ (Z.bucket_size (Z.selected_subset i hr)).1))

end QGCT.Quantum.Scope.Masking.Anchors
