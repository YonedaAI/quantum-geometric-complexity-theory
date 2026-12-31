module

public import QGCT.Catalog.Saturation
public import Mathlib.Data.Fintype.Perm

/-!
# A factorial bound on the number of maximal available pools

The gate permutation argument follows the counting proof in
`Cslib.Computability.Circuit.Counting`. Here no output label is needed.
Before saturation, maximality forces exactly the full budget of distinct
gates, removing both the output factor and the sum over smaller sizes.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

/-- Widen the gate references and remove the topological ordering by relabeling. -/
def present (p : Program signature m r) (π : Equiv.Perm (Fin r)) :
    Fin r → Line signature m r :=
  fun i => (p.lines (π.symm i)).mapWires (Wire.Renaming.ofPermutation π)

theorem present_eval (p : Program signature m r) (π : Equiv.Perm (Fin r))
    (x : BitString m) (v : Fin r → Bool) (i : Fin r) :
    (present p π i).eval interpretation x v =
      (p.lines (π.symm i)).eval interpretation x (v ∘ π) :=
  Line.eval_mapRenaming _ _ _ _ _ _ fun _ => rfl

/-- Equal gate equations determine the gate functions in presentation order. -/
theorem functions_eq {p q : Program signature m r} {π σ : Equiv.Perm (Fin r)}
    (he : present p π = present q σ) (i : Fin r) :
    p.gateFunction interpretation (π.symm i) = q.gateFunction interpretation (σ.symm i) := by
  funext x
  let v := p.eval interpretation x ∘ π.symm
  have hv : v ∘ σ = q.eval interpretation x := by
    apply q.eq_eval_of_forall_lines_eval
    intro a
    have hs : (present q σ (σ a)).eval interpretation x v = v (σ a) := by
      rw [← he, present_eval]
      simpa [v, Function.comp_def] using p.lines_eval interpretation x (π.symm (σ a))
    simpa [present_eval] using hs
  simpa [v, Program.gateFunction] using congrFun hv (σ.symm i)

theorem subset_of_present_eq {p q : Program signature m r} {π σ : Equiv.Perm (Fin r)}
    (he : present p π = present q σ) :
    available interpretation p ⊆ available interpretation q := by
  rintro _ ⟨(j|j),rfl⟩
  · exact ⟨.input j,rfl⟩
  refine ⟨.gate (σ.symm (π j)), ?_⟩
  rw [Program.wireFunction_gate,Program.wireFunction_gate]
  simpa using (functions_eq he (π j)).symm

theorem present_injective (h : m + r ≤ 2 ^ (2 ^ m)) :
    Nonempty ((Peak m r × Equiv.Perm (Fin r)) ↪ (Fin r → Line signature m r)) := by
  choose p hp hir using fun P : Peak m r => P.program h
  refine ⟨⟨fun x => present (p x.1) x.2, ?_⟩⟩
  rintro ⟨P,π⟩ ⟨Q,σ⟩ he
  change present (p P) π = present (p Q) σ at he
  have hpq : P = Q := by
    apply Subtype.ext
    rw [← hp P, ← hp Q]
    exact Set.Subset.antisymm (subset_of_present_eq he) (subset_of_present_eq he.symm)
  subst Q
  have hs : π.symm = σ.symm := Equiv.ext (fun i => hir P (functions_eq he i))
  exact Prod.ext rfl (by simpa using congrArg Equiv.symm hs)

/-- The number of maximal feasible pools, before the full universe fits. -/
theorem factorial_bound (h : m + r ≤ 2 ^ (2 ^ m)) :
    Fintype.card (Peak m r) * r.factorial ≤ letters m r ^ r := by
  obtain ⟨e⟩ := present_injective h
  have ht := Fintype.card_le_of_injective (fun x i => lineCode m r (e x i))
    (fun x y he => e.injective (funext fun i => (lineCode m r).injective (congrFun he i)))
  simpa only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun] using ht

end QGCT.Catalog
