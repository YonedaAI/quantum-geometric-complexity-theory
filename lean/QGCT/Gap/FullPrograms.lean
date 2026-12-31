module

public import QGCT.Gap.FullLower

/-!
# From closure to actual shared De Morgan programs

A program contributes at most one distinct generating node per
AND, OR or NOT. Gates producing constants contribute none. Full
sensitivity therefore gives a lower bound for the nonconstant
operation count even when constant signals are free.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Full

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n k : ℕ} {f : Bit n}

def primary (i : Fin n) : Bit n := fun x => x i
def basis (n : ℕ) := univ.image (primary (n := n))

theorem primary_injective (n : ℕ) : Function.Injective (primary (n := n)) := by
  intro i j he
  have h := congrFun he (fun a => decide (a = i))
  simpa [primary,eq_comm] using h

@[simp] theorem basis_card (n : ℕ) : (basis n).card = n := by
  rw [basis,card_image_of_injective _ (primary_injective n),card_univ,Fintype.card_fin]

theorem basis_independent (n : ℕ) : Independent (basis n) := by
  intro ω
  refine ⟨fun i => ω (primary i),?_⟩
  intro u h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  rfl

theorem basis_sensitive (h : ∀ i x, f (Function.update x i (!(x i))) ≠ f x) :
    Sensitive (basis n) f := by
  intro u hu x y hxy hh
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  have he : y = Function.update x i (!(x i)) := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact Branch.complement_eq hxy
    rw [Function.update_of_ne hj]
    exact (hh _ (mem_image_of_mem primary (mem_univ j))
      (fun he => hj (primary_injective n he))).symm
  rw [he]
  exact (h i x).symm

def paid (o : Op) := Branch.binary o + notCost o

theorem paid_le (o : Op) : paid o ≤ 1 := by cases o <;> simp [paid,Branch.binary]

theorem spent_le (p : Program signature n k) : p.cost paid ≤ k := by
  induction p with
  | empty => exact le_rfl
  | gate _ l ih => exact Nat.add_le_add ih (paid_le _)

theorem insert_node {D : Finset (Node n)} (o : Op)
    (v : Fin (signature.Arity o) → Bit n) (hv : ∀ i, v i ∈ Span (basis n) D) :
    ∃ T : Finset (Node n), D ⊆ T ∧ applyGate o v ∈ Span (basis n) T ∧
      T.card ≤ D.card + paid o := by
  have add (b : Node n) (hb : ∀ u ∈ b.args, u ∈ Span (basis n) D)
      (he : applyGate o v = b.out) (hp : paid o = 1) :
      ∃ T : Finset (Node n), D ⊆ T ∧ applyGate o v ∈ Span (basis n) T ∧
        T.card ≤ D.card + paid o := by
    rw [he,hp]
    exact ⟨insert b D,subset_insert _ _,step (mem_insert_self _ _)
      (fun u h => span_mono (subset_insert _ _) (hb u h)),card_insert_le _ _⟩
  cases o with
  | const a => exact ⟨D,Finset.Subset.rfl,start (Or.inr ⟨a,rfl⟩),le_rfl⟩
  | not =>
    apply add (.flip (v 0)) _ rfl rfl
    simpa [Node.args] using hv 0
  | and =>
    apply add (.pair false (v 0) (v 1)) _ _ rfl
    · simpa [Node.args] using And.intro (hv 0) (hv 1)
    funext x
    change (v 0 x && v 1 x) = op false (v 0 x) (v 1 x)
    cases v 0 x <;> rfl
  | or =>
    apply add (.pair true (v 0) (v 1)) _ _ rfl
    · simpa [Node.args] using And.intro (hv 0) (hv 1)
    funext x
    change (v 0 x || v 1 x) = op true (v 0 x) (v 1 x)
    cases v 0 x <;> rfl

theorem program_span (p : Program signature n k) :
    ∃ D : Finset (Node n), available interpretation p ⊆ Span (basis n) D ∧
      D.card ≤ p.cost paid := by
  induction p with
  | empty =>
    refine ⟨∅,?_,le_rfl⟩
    rintro _ ⟨w,rfl⟩
    cases w with
    | input i => exact start (Or.inl (mem_image_of_mem primary (mem_univ i)))
    | gate i => exact Fin.elim0 i
  | gate p l ih =>
    obtain ⟨D,hs,hd⟩ := ih
    obtain ⟨T,ht,hh,hc⟩ := insert_node (D := D) l.op
      (fun i => p.wireFunction interpretation (l.wires i))
      (fun i => hs ⟨l.wires i,rfl⟩)
    refine ⟨T,?_,hc.trans (Nat.add_le_add_right hd _)⟩
    rintro _ ⟨w,rfl⟩
    cases w with
    | input i => exact start (Or.inl (mem_image_of_mem primary (mem_univ i)))
    | gate i =>
      induction i using Fin.lastCases with
      | last =>
        rw [Program.wireFunction_gate,Program.gateFunction_gate_last]
        exact hh
      | cast j => exact span_mono ht (hs ⟨.gate j,by rw [Program.wireFunction_gate,
          Program.wireFunction_gate,Program.gateFunction_gate_castSucc]⟩)

theorem program_lower (h : ∀ i x, f (Function.update x i (!(x i))) ≠ f x)
    (p : Program signature n k) (hp : f ∈ available interpretation p) :
    4*(n-1) ≤ p.cost paid := by
  obtain ⟨D,hs,hd⟩ := program_span p
  have he := (four_lower (basis_independent n) (basis_sensitive h) (hs hp)).trans hd
  rwa [basis_card] at he

theorem gate_lower (h : ∀ i x, f (Function.update x i (!(x i))) ≠ f x) :
    4*(n-1) ≤ complexity interpretation (single f) := by
  apply le_complexity_iff.mpr
  intro C hC
  exact (program_lower h C.program ⟨C.outputs 0,funext fun x => congrFun (hC x) 0⟩).trans
    (spent_le _)

theorem parity_lower (n : ℕ) : 4*(n-1) ≤ complexity interpretation (single (parity n)) :=
  gate_lower (fun i x => by simp [parity_update_not])

end QGCT.Gap.Slices.Full
