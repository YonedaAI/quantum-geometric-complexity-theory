module

public import QGCT.Gap.TupleSquareRoot

/-!
# A stronger literal DAG count

Count both newly paid outputs and the helper wires in each
program prefix. Unlike the submodular charge, all records
survive an ordinary program. The literal bound uses each
unordered pair of helpers at most once.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Square

open Terminal renaming count → tally

variable {E H U V W : Pool n} {x y z : BooleanFunction n} {r a c : ℕ}
  {o : Op} {v : Fin (signature.Arity o) → BooleanFunction n}

variable {f : Code n → BooleanFunction n}


def Budget (E H : Pool n) (f : Code n → BooleanFunction n) (U : Pool n) (b : ℕ) :=
  tally E U + tally H U ≤ b ∧ 2*tally E U ≤ hits E H f U

theorem Budget.step (hd : Disjoint E H) (hf : Certifies E H f)
    (hv : ∀ i, v i ∈ U) (h : Budget E H f U b) :
    Budget E H f (insert (applyGate o v) U) (b+1) := by
  obtain ⟨h₁,h₂⟩ := h
  by_cases ht : applyGate o v ∈ E
  · by_cases hn : applyGate o v ∈ U
    · rw [Set.insert_eq_of_mem hn]
      exact ⟨h₁.trans (Nat.le_succ _),h₂⟩
    have := Terminal.stable (Set.disjoint_left.mp hd ht) U
    have := Terminal.grow E U (applyGate o v)
    have := gain hf hv ht hn
    constructor <;> omega
  have := Terminal.stable ht U
  have := Terminal.grow H U (applyGate o v)
  have := hits_mono E H f (Set.subset_insert (applyGate o v) U)
  constructor <;> omega

theorem program (he : Disjoint E (inputs n)) (hd : Disjoint E H)
    (hf : Certifies E H f) (hi : tally H (inputs n) ≤ k)
    {g : ℕ} (p : Program signature n g) :
    ∃ U, available interpretation p ⊆ U ∧ Budget E H f U (g+k) := by
  induction p with
  | empty =>
    refine ⟨inputs n,?_,?_⟩
    · rintro _ ⟨w,rfl⟩
      cases w with
      | input i => exact ⟨i,rfl⟩
      | gate i => exact Fin.elim0 i
    simp only [Budget,Terminal.no_inputs he,mul_zero,zero_add]
    exact ⟨hi,Nat.zero_le _⟩
  | @gate g p l ih =>
    obtain ⟨U,hu,hh⟩ := ih
    let w := fun i => p.wireFunction interpretation (l.wires i)
    have hw (i) : w i ∈ U := hu ⟨_,rfl⟩
    rw [Nat.add_right_comm]
    refine ⟨_,?_,hh.step hd hf hw⟩
    rintro _ ⟨u,rfl⟩
    cases u with
    | input i => exact Set.mem_insert_of_mem _ (hu ⟨.input i,rfl⟩)
    | gate i =>
      induction i using Fin.lastCases with
      | last => apply Set.mem_insert_iff.mpr; left; rw [Program.wireFunction_gate,
          Program.gateFunction_gate_last]; rfl
      | cast j => exact Set.mem_insert_of_mem _ (hu ⟨.gate j,by rw [Program.wireFunction_gate,
          Program.wireFunction_gate,Program.gateFunction_gate_castSucc]⟩)

theorem literal (he : Disjoint E (inputs n)) (hd : Disjoint E H)
    (hf : Certifies E H f) (hi : tally H (inputs n) ≤ k) :
    ∃ m, E.ncard + m ≤ poolCost E + k ∧ 2*E.ncard ≤ m*(m+1) := by
  obtain ⟨p,hp⟩ := poolCost_spec E
  obtain ⟨U,hu,h₁,h₂⟩ := program he hd hf hi p
  have he := Terminal.exact_count (hp.trans hu)
  rw [he] at h₁ h₂
  exact ⟨_,h₁,h₂.trans (hits_le _ _ _ _)⟩

theorem ordinary (he : Disjoint E (inputs n)) (hd : Disjoint E H)
    (hf : Certifies E H f) (hi : tally H (inputs n) ≤ k) :
    E.ncard + Nat.sqrt (2*E.ncard) ≤ poolCost E + k := by
  obtain ⟨m,hm,h⟩ := literal he hd hf hi
  have hh : Nat.sqrt (2*E.ncard) < m+1 :=
    Nat.sqrt_lt.mpr (h.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega)))
  omega

end Square

end QGCT.Gap.Tuple