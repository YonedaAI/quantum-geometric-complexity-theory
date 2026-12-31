module

public import QGCT.Gap.TupleProbeMixed

/-!
# Counting distinct mixed gates of an actual shared program

A signal that serves a label cannot have occurred at any
earlier line. Count the set of mixed truth tables, then
bound the savings by the number of such tables times the
largest number of labels requiring service at a single line.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Probe

open PairTests.Isolation (Static)
open Indicator (pin mark blank mux cofactor active inactive)
open Slices

variable {v : Fin k → BooleanFunction n} {f : BooleanFunction n}
  {U V W : Pool (n+(k+1))} {x y z : BooleanFunction (n+(k+1))}
  {i j : Fin (k+1)} {c t : ℕ}

variable {o : Op} {w : Fin (signature.Arity o) → BooleanFunction (n+(k+1))}

variable {g : ℕ} {p : Program signature (n+(k+1)) g}

def signal (p : Program signature (n+(k+1)) g) (l : Line signature (n+(k+1)) g) :=
  applyGate l.op (fun i => p.wireFunction interpretation (l.wires i))

def sites : {g : ℕ} → Program signature (n+(k+1)) g → Pool (n+(k+1))
  | _, .empty => ∅
  | _, .gate p l =>
    if Mixed (available interpretation p) (signal p l)
    then insert (signal p l) (sites p) else sites p

def width : {g : ℕ} → Program signature (n+(k+1)) g → ℕ
  | _, .empty => 0
  | _, .gate p l =>
    if Mixed (available interpretation p) (signal p l)
    then max (tasks (available interpretation p) (signal p l)).card (width p) else width p

theorem retain (p : Program signature (n+(k+1)) g) (l : Line signature (n+(k+1)) g) :
    insert (signal p l) (available interpretation p) ⊆ available interpretation (p.gate l) := by
  rintro x hx
  rcases Set.mem_insert_iff.mp hx with rfl|⟨w,rfl⟩
  · exact ⟨.gate (Fin.last g),by rw [Program.wireFunction_gate,
      Program.gateFunction_gate_last]; rfl⟩
  cases w with
  | input j => exact ⟨.input j,rfl⟩
  | gate j => exact ⟨.gate j.castSucc,by rw [Program.wireFunction_gate,
      Program.wireFunction_gate,Program.gateFunction_gate_castSucc]⟩

theorem sites_subset (p : Program signature (n+(k+1)) g) : sites p ⊆ available interpretation p := by
  induction p with
  | empty => exact Set.empty_subset _
  | gate p l ih =>
    apply Set.Subset.trans _ (retain p l)
    rw [sites]
    split
    · exact Set.insert_subset_insert ih
    exact ih.trans (Set.subset_insert _ _)

theorem Mixed.absent (h : Mixed U z) : z ∉ U := by
  obtain ⟨_,i,⟨hl,h⟩,_⟩ := h
  intro hz
  rcases h with h|⟨hs,h⟩
  · exact h _ hz i rfl
  exact h _ hz hs hl

theorem width_bound (p : Program signature (n+(k+1)) g) : width p ≤ k+1 := by
  induction p with
  | empty => exact Nat.zero_le _
  | gate p l ih =>
    rw [width]
    split
    · exact max_le (by simpa using card_le_univ (tasks (available interpretation p)
        (signal p l))) ih
    exact ih

theorem site_bound (p : Program signature (n+(k+1)) g) :
    debit p ≤ width p * (sites p).ncard := by
  induction p with
  | empty => exact Nat.zero_le _
  | @gate g p l ih =>
    let w := fun i => p.wireFunction interpretation (l.wires i)
    have hw (i) : w i ∈ available interpretation p := ⟨l.wires i,rfl⟩
    let U := available interpretation p
    let z := signal p l
    change debit p + excess U z ≤ _
    rw [width,sites]
    by_cases h : Mixed U z
    · rw [ite_eq_left h,ite_eq_left h,Set.ncard_insert_of_notMem (fun h' => h.absent (sites_subset p h')),
        Nat.mul_add,Nat.mul_one]
      exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
        ((local_bound hw).trans (le_max_left _ _))
    rw [ite_eq_right h,ite_eq_right h]
    have : excess U z = 0 := Nat.eq_zero_of_not_pos (fun hh => h (mixed_of_excess hw hh))
    rwa [this,Nat.add_zero]

theorem tradeoff (hv : ∀ i, ¬ Static (v i)) (hp : mux v ∈ available interpretation p) :
    poolCost (Set.range v) + 2*k ≤ g + width p * (sites p).ncard :=
  (program_lower hv hp).trans (Nat.add_le_add_left (site_bound p) _)

theorem mixed_lower (hv : ∀ i, ¬ Static (v i)) (hp : mux v ∈ available interpretation p) :
    poolCost (Set.range v) + 2*k ≤ g + (k+1) * (sites p).ncard :=
  (tradeoff hv hp).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (width_bound p)) _)

theorem unmixed (hv : ∀ i, ¬ Static (v i)) (hp : mux v ∈ available interpretation p)
    (h : sites p = ∅) : poolCost (Set.range v) + 2*k ≤ g := by
  simpa [h] using tradeoff hv hp


end Probe

end QGCT.Gap.Tuple
