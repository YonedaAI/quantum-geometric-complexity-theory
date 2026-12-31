module

public import QGCT.Transfer.Prices
public import QGCT.Submodular.Finite

/-!
# Gate prices with diminishing returns

Integral units with a common positive gate budget b are equivalent to
rational prices in multiples of 1/b. The floor in `toPrice` is used only
to compare with actual DAG size. Submodularity is asserted for the
unrounded price.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT

structure SubmodPrice (n b : ℕ) where
  value : Pool n → ℕ
  mono : Monotone value
  free : value (inputs n) = 0
  submod (s t : Pool n) : value (s ∪ t) + value (s ∩ t) ≤ value s + value t
  step (s : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ i, v i ∈ s) : value (insert (applyGate o v) s) ≤ value s + b

namespace SubmodPrice

variable {n b : ℕ} (p : SubmodPrice n b)

def toPrice (hb : 0 < b) : Price n where
  value s := p.value s / b
  mono _ _ h := Nat.div_le_div_right (p.mono h)
  free := by simp [p.free]
  step s o v hv := by
    simpa only [Nat.add_div_right _ hb] using Nat.div_le_div_right (c := b) (p.step s o v hv)

theorem value_le (s : Pool n) : p.value s ≤ (optimalPrice n).value s * b := by
  have prog {g : ℕ} (c : Program signature n g) :
      p.value (available interpretation c) ≤ g * b := by
    induction c with
    | empty =>
      rw [Nat.zero_mul]
      refine (p.mono (show available interpretation .empty ⊆ inputs n from ?_)).trans p.free.le
      rintro _ ⟨w, rfl⟩
      cases w with
      | input i => exact ⟨i, rfl⟩
      | gate i => exact Fin.elim0 i
    | @gate g c line ih =>
      let s := available interpretation c
      let v := fun i => c.wireFunction interpretation (line.wires i)
      have hv : ∀ i, v i ∈ s := fun i => ⟨line.wires i, rfl⟩
      rw [Nat.succ_mul]
      refine le_trans (p.mono ?_) ((p.step s line.op v hv).trans (Nat.add_le_add_right ih b))
      rintro _ ⟨w, rfl⟩
      cases w with
      | input i => exact Set.mem_insert_of_mem _ ⟨.input i, rfl⟩
      | gate i =>
        induction i using Fin.lastCases with
        | last =>
          apply Set.mem_insert_iff.mpr
          left
          rw [Program.wireFunction_gate, Program.gateFunction_gate_last]
          rfl
        | cast j =>
          apply Set.mem_insert_of_mem
          exact ⟨.gate j, by rw [Program.wireFunction_gate, Program.wireFunction_gate,
            Program.gateFunction_gate_castSucc]⟩
  obtain ⟨c,h⟩ := poolCost_spec s
  exact (p.mono h).trans (prog c)

theorem circuit_bound (f : BooleanFunction n) :
    p.value {f} ≤ complexity interpretation (single f) * b := by
  simpa only [optimalPrice_singleton] using p.value_le {f}

end SubmodPrice

namespace Balance

variable {n M L : ℕ}

abbrev Tables (n : ℕ) := Finset (BooleanFunction n)

def projections (n : ℕ) : Tables n := univ.image (fun i x => x i)

theorem mem_projections (f : BooleanFunction n) : f ∈ projections n ↔ f ∈ inputs n := by
  simp [projections, inputs]

def moves (s : Tables n) : Tables n :=
  univ.biUnion fun o : Op =>
    (univ : Finset (Fin (signature.Arity o) → ↥(s ∪ projections n))).image
      (fun v => applyGate o fun j => (v j).val)

theorem move_mem (s : Tables n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (h : ∀ j, v j ∈ s ∪ projections n) : applyGate o v ∈ moves s :=
  mem_biUnion.mpr ⟨o, mem_univ _, mem_image.mpr ⟨fun j => ⟨v j, h j⟩, mem_univ _, rfl⟩⟩

theorem branches (s : Tables n) (hs : s.card < M) : (moves s).card ≤ 5*(M+n)^2 := by
  have ht : (s ∪ projections n).card ≤ M+n :=
    (card_union_le _ _).trans (Nat.add_le_add hs.le
      (card_image_le.trans (by simp)))
  unfold moves
  refine card_biUnion_le.trans ?_
  have step (o : Op) : ((univ : Finset (Fin (signature.Arity o) → ↥(s ∪ projections n))).image
      (fun v => applyGate o fun j => (v j).val)).card ≤ (M+n)^2 := by
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    exact (Nat.pow_le_pow_left ht _).trans
      (Nat.pow_le_pow_right (by omega) (by cases o <;> simp))
  exact (sum_le_sum (s := univ) fun o _ => step o).trans (by simp)

def paid (s : Pool n) : Tables n := s.toFinset \ projections n

theorem mem_paid (s : Pool n) (f : BooleanFunction n) :
    f ∈ paid s ↔ f ∈ s ∧ f ∉ inputs n := by
  simp [paid, mem_projections]

theorem paid_mono : Monotone (paid (n := n)) := by
  intro s t h f hf
  rw [mem_paid] at hf ⊢
  exact ⟨h hf.1, hf.2⟩

theorem paid_union (s t : Pool n) : paid (s ∪ t) = paid s ∪ paid t := by
  ext f
  simp only [mem_paid, mem_union, Set.mem_union]
  tauto

theorem paid_inter (s t : Pool n) : paid (s ∩ t) = paid s ∩ paid t := by
  ext f
  simp only [mem_paid, mem_inter, Set.mem_inter_iff]
  tauto

theorem paid_inputs : paid (inputs n) = ∅ := by
  ext f
  simp [mem_paid]

variable {v : Tables n → ℕ}

private lemma subtract_base {a b c d z : ℕ} (h : a+b ≤ c+d)
    (ha : z ≤ a) (hb : z ≤ b) : a-z + (b-z) ≤ c-z + (d-z) := by omega

private lemma subtract_step {x y z b : ℕ} (h : x ≤ y + b) : x-z ≤ y-z + b := by omega

def High.price (h : High moves M L v) : SubmodPrice n (L*(2*M+1)) where
  value s := v (paid s) - v ∅
  mono _ _ hst := Nat.sub_le_sub_right (h.squares.mono (paid_mono hst)) _
  free := by rw [paid_inputs, Nat.sub_self]
  submod s t := by
    rw [paid_union, paid_inter]
    have h₁ := h.squares.submodular (paid s) (paid t)
    have h₂ (u : Tables n) : v ∅ ≤ v u := h.squares.mono (empty_subset _)
    exact subtract_base h₁ (h₂ _) (h₂ _)
  step s o y hy := by
    have hm : applyGate o y ∈ moves (paid s) := by
      apply move_mem
      intro j
      simp only [mem_union, mem_paid, mem_projections]
      exact or_iff_not_imp_right.mpr fun hj => ⟨hy j, hj⟩
    have hs : paid (insert (applyGate o y) s) ⊆ insert (applyGate o y) (paid s) := by
      intro f hf
      obtain ⟨hf,hf₂⟩ := (mem_paid _ _).mp hf
      exact mem_insert.mpr ((Set.mem_insert_iff.mp hf).imp_right fun hh => (mem_paid _ _).mpr ⟨hh,hf₂⟩)
    have hb : v (paid (insert (applyGate o y) s)) ≤ v (paid s) + L*(2*M+1) :=
      (h.squares.mono hs).trans (h.step _ hm)
    exact subtract_step hb

end Balance
end QGCT
