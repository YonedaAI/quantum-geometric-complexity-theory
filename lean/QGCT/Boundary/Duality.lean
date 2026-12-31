module

public import QGCT.Coverage.Ceiling

/-!
# Unordered gate rules and exact shared circuit cost
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Boundary

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Coverage

variable {n : ℕ} {ι : Type*}

/-- A rule records truth tables rather than addresses of earlier gates. -/
structure Rule (n : ℕ) where
  op : Op
  args : Fin (signature.Arity op) → Fn n

def Hits (r : Rule n) (U : Pool n) : Prop :=
  (∀ j, r.args j ∈ U) ∧ applyGate r.op r.args ∉ U

def Crosses (Γ : Finset (Rule n)) (U : Pool n) : Prop :=
  ∃ r ∈ Γ, Hits r U

def Cut (T U : Pool n) : Prop := inputs n ⊆ U ∧ ¬T ⊆ U

/-- The quantified cost bound certified by the chosen list of cuts.
The rule set is allowed to contain mutually dependent lines. -/
def Lower (A : ι → Pool n) (I : Finset ι) (s : ℕ) : Prop :=
  ∀ Γ : Finset (Rule n), (∀ i ∈ I, Crosses Γ (A i)) → s ≤ Γ.card

/-- If every pool extending the current pool and failing the goal
admits a selected exit, one can always fire a fresh rule. -/
theorem extend (T U : Pool n) (Γ : Finset (Rule n))
    (h : ∀ V : Pool n, U ⊆ V → ¬T ⊆ V → Crosses Γ V) :
    poolCost T ≤ poolCost U + Γ.card := by
  induction Γ using Finset.strongInductionOn generalizing U with
  | _ Γ ih =>
    by_cases done : T ⊆ U
    · exact le_trans ((optimalPrice n).mono done) (Nat.le_add_right _ _)
    obtain ⟨r, hr, hv, _⟩ := h U Set.Subset.rfl done
    let t := applyGate r.op r.args
    have step : poolCost (insert t U) ≤ poolCost U + 1 :=
      (optimalPrice n).step U r.op r.args hv
    have rest : poolCost T ≤ poolCost (insert t U) + (Γ.erase r).card := by
      apply ih (Γ.erase r) (erase_ssubset hr)
      intro V hs hn
      obtain ⟨e, he, hits⟩ := h V (Set.Subset.trans (Set.subset_insert _ _) hs) hn
      have ne : e ≠ r := by
        rintro rfl
        exact hits.2 (hs (Set.mem_insert _ _))
      exact ⟨e, mem_erase.mpr ⟨ne, he⟩, hits⟩
    have size := card_erase_add_one hr
    omega

theorem lower (T : Pool n) :
    Lower (fun j : {U : Pool n // Cut T U} => j.val) univ (poolCost T) := by
  intro Γ h
  have hf : poolCost (inputs n) = 0 := (optimalPrice n).free
  have hu := extend T (inputs n) Γ
    (fun V hv hn => h ⟨V, hv, hn⟩ (mem_univ _))
  rwa [hf, zero_add] at hu

/-- Forgetting the order can only merge repeated rules. -/
theorem extract {g : ℕ} (p : Program signature n g) :
    ∃ Γ : Finset (Rule n), Γ.card ≤ g ∧
      ∀ U : Pool n, inputs n ⊆ U → ¬Crosses Γ U → available interpretation p ⊆ U := by
  induction p with
  | empty =>
    refine ⟨∅, le_rfl, ?_⟩
    rintro U hu _ _ ⟨w, rfl⟩
    cases w with
    | input i => exact hu ⟨i,rfl⟩
    | gate i => exact Fin.elim0 i
  | @gate g p line ih =>
    obtain ⟨Γ, size, ih⟩ := ih
    let r : Rule n := ⟨line.op, fun i => p.wireFunction interpretation (line.wires i)⟩
    refine ⟨insert r Γ, (card_insert_le _ _).trans (Nat.add_le_add_right size _), ?_⟩
    intro U hu h
    have old := ih U hu (fun ⟨e, he, hit⟩ => h ⟨e, mem_insert_of_mem he, hit⟩)
    rintro _ ⟨w,rfl⟩
    cases w with
    | input i => exact hu ⟨i,rfl⟩
    | gate i =>
      induction i using Fin.lastCases with
      | last =>
        rw [Program.wireFunction_gate, Program.gateFunction_gate_last]
        exact by_contra fun hn => h ⟨r, mem_insert_self _ _,
          fun j => old ⟨line.wires j,rfl⟩, hn⟩
      | cast j =>
        rw [Program.wireFunction_gate, Program.gateFunction_gate_castSucc]
        exact old ⟨.gate j,rfl⟩

/-- A candidate cheap replacement cannot be missed by the entire family. -/
theorem obstruction {A : ι → Pool n} {I : Finset ι} {s : ℕ}
    (h : Lower A I s) (S : Pool n) (hs : ∀ i ∈ I, Cut S (A i)) :
    s ≤ poolCost S := by
  obtain ⟨p,hp⟩ := poolCost_spec S
  obtain ⟨Γ,size,hΓ⟩ := extract p
  apply le_trans (h Γ _) size
  intro i hi
  exact by_contra fun hn => (hs i hi).2 (hp.trans (hΓ _ (hs i hi).1 hn))

theorem exact_cost (T : Pool n) (s : ℕ) :
    Lower (fun j : {U : Pool n // Cut T U} => j.val) univ s ↔ s ≤ poolCost T :=
  ⟨fun h => obstruction h T fun j _ => j.property,
    fun hs Γ h => hs.trans (lower T Γ h)⟩
end QGCT.Boundary
