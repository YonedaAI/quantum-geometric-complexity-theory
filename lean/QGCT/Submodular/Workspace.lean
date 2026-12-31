module

public import QGCT.Submodular.Scale

/-!
# Trading time for a code length

When a derivation can be executed in M slots, writing or erasing a
table costs at most L in the uncorrected code. Consequently, the large
price obtained at capacity M gives a very small lower bound on any
function with a short, narrow computation. This concerns that specific
construction, not the supremum over submodular prices.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Balance

variable {X : Type*} [DecidableEq X] [Fintype X]
    {M L B n : ℕ} {act : Finset X → Finset X}

/-- A run starts empty, at most M distinct items are live, and it may
drop any subset of its stored items at zero gate cost. -/
inductive Run (act : Finset X → Finset X) (M : ℕ) : ℕ → Finset X → Prop where
  | empty : Run act M 0 ∅
  | gate {s x g} : Run act M g s → s.card < M → x ∈ act s → Run act M (g+1) (insert x s)
  | drop {s t g} : Run act M g s → t ⊆ s → Run act M g t

omit [Fintype X] in
theorem Run.size {g : ℕ} {s : Finset X} (h : Run act M g s) : s.card ≤ M ∧ s.card ≤ g := by
  induction h with
  | empty => simp
  | @gate s x g _ hs _ ih =>
    exact ⟨(card_insert_le x s).trans hs,
      (card_insert_le x s).trans (Nat.add_le_add_right ih.2 _)⟩
  | drop _ ht ih => exact ⟨(card_le_card ht).trans ih.1,(card_le_card ht).trans ih.2⟩

variable {hB : 1 ≤ B} {hM : M ≤ B}
    {br : ∀ s, s.card < M → (act s).card ≤ B} {k : Finset X → ℕ}

theorem erase_cost (hk : (poolSystem act hB hM br).Code ∅ L k)
    (t u : Finset X) (hu : (t ∪ u).card ≤ M) :
    k t ≤ k (t ∪ u) + u.card * L := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert x u hx ih =>
    rw [union_insert] at hu ⊢
    rw [card_insert_of_notMem hx, Nat.succ_mul]
    specialize ih ((card_le_card (subset_insert _ _)).trans hu)
    by_cases ha : x ∈ t ∪ u
    · rw [insert_eq_of_mem ha]; omega
    rw [card_insert_of_notMem ha] at hu
    have he := hk.down (occurs (show (t ∪ u).card < M from hu) ha)
    omega

theorem Run.cost {g : ℕ} {s : Finset X} (h : Run act M g s)
    (hk : (poolSystem act hB hM br).Code ∅ L k) :
    k s + s.card * L ≤ k ∅ + 2*g*L := by
  induction h with
  | empty => simp
  | @gate s x g hr hs hx ih =>
    have he : k (insert x s) ≤ k s + L := by
      apply hk.up
      change _ ∈ if s.card < M then (act s).image (fun y => insert y s) else ∅
      rw [ite_eq_left hs]
      exact mem_image_of_mem _ hx
    have hl := Nat.mul_le_mul_right L (card_insert_le x s)
    rw [Nat.succ_mul] at hl
    linarith only [ih,he,hl]
  | @drop s t g hr ht ih =>
    have hs : t ∪ (s \ t) = s := union_sdiff_of_subset ht
    have he := erase_cost hk t (s \ t) (by rw [hs]; exact hr.size.1)
    rw [hs] at he
    have hq := congrArg (fun x => x*L) (card_sdiff_add_card_eq_card ht)
    simp only [Nat.add_mul] at hq
    omega

/-- Unrestricted programs of at most M gates fit even if no wire is
erased before the last gate. Extra table identities can only help. -/
theorem run_program {g : ℕ} (c : Program signature n g) (hg : g ≤ M) :
    ∃ s : Tables n, Run moves M g s ∧
      ∀ f ∈ available interpretation c, f ∈ s ∪ projections n := by
  induction c with
  | empty =>
    refine ⟨∅,.empty,?_⟩
    rintro _ ⟨w,rfl⟩
    cases w with
    | input i => exact mem_union_right _ ((mem_projections _).mpr ⟨i,rfl⟩)
    | gate i => exact Fin.elim0 i
  | @gate g c line ih =>
    obtain ⟨s,hr,hs⟩ := ih (by omega)
    let v := fun i => c.wireFunction interpretation (line.wires i)
    let y := applyGate line.op v
    refine ⟨insert y s,hr.gate (hr.size.2.trans_lt hg)
      (move_mem s line.op v fun i => hs _ ⟨line.wires i,rfl⟩),?_⟩
    have inc : s ∪ projections n ⊆ insert y s ∪ projections n :=
      union_subset_union (subset_insert _ _) Subset.rfl
    rintro _ ⟨w,rfl⟩
    cases w with
    | input i => exact inc (hs _ ⟨.input i,rfl⟩)
    | gate i =>
      induction i using Fin.lastCases with
      | last =>
        rw [Program.wireFunction_gate, Program.gateFunction_gate_last]
        exact mem_union_left _ (mem_insert_self _ _)
      | cast j =>
        rw [Program.wireFunction_gate, Program.gateFunction_gate_castSucc]
        exact inc (hs _ ⟨.gate j, rfl⟩)

theorem run_cost (f : BooleanFunction n) (hf : complexity interpretation (single f) ≤ M) :
    Run moves M (complexity interpretation (single f)) (paid {f}) := by
  rw [← optimalPrice_singleton] at hf ⊢
  obtain ⟨c,hc⟩ := poolCost_spec ({f} : Pool n)
  obtain ⟨s,hr,hs⟩ := run_program c hf
  apply hr.drop
  intro t ht
  obtain ⟨ht,hn⟩ := (mem_paid _ _).mp ht
  exact (mem_union.mp (hs _ (hc ht))).resolve_right fun h => hn ((mem_projections _).mp h)

end QGCT.Balance
