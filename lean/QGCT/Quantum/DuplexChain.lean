module

public import QGCT.Quantum.DuplexGrowth
public import QGCT.Quantum.ConeObstruction

/-!
# Strictness and the repeated-disjunction example

Any chain reading one raw wire per gate has smaller side one.
Arbitrarily large jumps of total support occur even without dead gates.
On every valid forward-table address, disjunction is constant in the
entire table, including on the all-zero table.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics
open QGCT.Quantum.Backbone QGCT.Quantum.Components

namespace QGCT.Quantum.Cone.Duplex

variable {n m : ℕ} (u : ℕ → Fin n)

open Chain

lemma raw (k : ℕ) (g : Fin k) :
    ∃ a i, ((chain u k).lines g).wires a = .input i := by
  induction k with
  | zero => exact Fin.elim0 g
  | succ k ih =>
    induction g using Fin.lastCases with
    | last =>
      rw [chain,Program.lines_gate_last]
      exact ⟨(0 : Fin 2),u (k+1),rfl⟩
    | cast g =>
      obtain ⟨a,i,h⟩ := ih g
      rw [chain,Program.lines_gate_castSucc]
      refine ⟨a,i,?_⟩
      rw [Line.mapWires_wires,h,Wire.Renaming.castSucc_apply,Wire.castSucc_input]

lemma chain_side (k : ℕ) (g : Fin k) : side (circuit u k) (.gate g) = 1 := by
  obtain ⟨a,i,ha⟩ := raw u k g
  let p : (circuit u k).Slot := ⟨g,a⟩
  have h := side_le (circuit u k) (.gate g) _ (slot_in (C := circuit u k) p)
  have he : (circuit u k).slotWire p = .input i := ha
  rw [he,span,inputs,card_singleton,max_self] at h
  exact le_antisymm h (positive_side _ _)

theorem chain_regular (k : ℕ) : Regular (circuit u k) (fun _ => 0) := by
  intro p
  rw [chain_side u k p.1,pow_zero,mul_one]
  exact positive_side _ _

/-- The new condition with d=0 does not imply the old one for any
fixed expansion exponent. -/
theorem strict {d : ℕ} (hn : 2^d < n) :
    ∃ C : Circuit signature n 1, C.size = n-1 ∧ C.NoDeadGates ∧
      Regular C (fun _ => 0) ∧ ¬Expands C (fun _ => d) := by
  have hpos : 0 < 2^d := by positivity
  let v (t : ℕ) : Fin n := ⟨t%n,Nat.mod_lt _ (by omega)⟩
  let C := circuit v (n-1)
  refine ⟨C,rfl,no_dead _ _,chain_regular _ _,?_⟩
  obtain ⟨g,⟨a,ha⟩,hs⟩ := occurrence v (show 1 ≤ n-1 by omega) le_rfl
  let p : C.Slot := ⟨g,a⟩
  have hu : inputs C (.gate p.1) = univ := by
    rw [inputs_eq]
    apply eq_univ_of_forall
    intro j
    have hv : v j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    exact hv ▸ hs j.val (by omega)
  intro h
  have he : C.slotWire p = .input (v (n-1)) := ha
  have hb := h p
  rw [span,hu,card_univ,Fintype.card_fin,he,span,inputs,card_singleton,max_self,one_mul] at hb
  exact hn.not_ge ((le_max_right _ _).trans hb)

/-- The mandatory edge out of vertex zero is outside the table.
It already makes the output of any full disjunction true. -/
theorem selector_saturates (hm : 4 < m) {e : Fin (m*m)} {z : BitString (m*m)}
    (h : ∀ x, directedHamiltonian m (mix (forward m 0) x z) = x e)
    (x : BitString (m*m)) : anyBit (m*m) (mix (forward m 0) x z) = true := by
  let a : Fin m := ⟨0,by omega⟩
  obtain ⟨π,_,hp⟩ := directedHamiltonian_iff.mp (h (fun _ => true))
  have he : finProdFinEquiv (a,π a) ∉ forward m 0 := by
    intro he
    have hs := mem_high.mp (mem_forward.mp he).1
    simp [a] at hs
  rw [anyBit,decide_eq_true_eq]
  refine ⟨finProdFinEquiv (a,π a),?_⟩
  simpa [mix,he] using hp a

end QGCT.Quantum.Cone.Duplex
