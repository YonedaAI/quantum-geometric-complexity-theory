module

public import QGCT.Quantum.ParityStage

/-!
# A concrete linear-size DAG with every prefix exposed
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Parity

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo

variable {n k t h d : ℕ} {x y : BitString n}

open scoped Classical

variable [NeZero n]

def scan (x : BitString n) : ℕ → Bool
  | 0 => false
  | k+1 => scan x k ^^ x (Fin.ofNat n k)

def chain (n : ℕ) [NeZero n] : (k : ℕ) → Program signature n (4*k+1)
  | 0 => Program.empty.gate ⟨.const false,fun i => i.elim0⟩
  | k+1 => stage (chain n k) (Fin.ofNat n k)

theorem chain_last (x : BitString n) (k : ℕ) :
    (chain n k).eval interpretation x (Fin.last (4*k)) = scan x k := by
  induction k with
  | zero => rw [chain,Program.eval_gate_last];rfl
  | succ k ih =>
    exact (stage_last (chain n k) (Fin.ofNat n k) x).trans (by rw [ih,scan])

theorem chain_keeps (x : BitString n) {j : ℕ} (hj : j ≤ k) :
    (chain n k).eval interpretation x ⟨4*j,by omega⟩ = scan x j := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact chain_last x 0
  | succ k ih =>
    rcases eq_or_lt_of_le hj with rfl|h
    · exact chain_last _ _
    let g : Fin (4*k+1) := ⟨4*j,by omega⟩
    exact (stage_keep (chain n k) (Fin.ofNat n k) x g).trans (ih (by omega))

def circuit (n : ℕ) [NeZero n] : Circuit signature n 1 :=
  ⟨chain n n,fun _ => .gate (Fin.last (4*n))⟩

@[simp] lemma size (n : ℕ) [NeZero n] : (circuit n).size = 4*n+1 := rfl

def gate (n : ℕ) [NeZero n] (j : ℕ) : Fin (circuit n).size :=
  ⟨4*min (j+1) n,by rw [size];omega⟩

theorem gate_read (x : BitString n) {j : ℕ} (hj : j < n) :
    (circuit n).program.trace interpretation x (.gate (gate n j)) = scan x (j+1) := by
  rw [show gate n j = ⟨4*(j+1),by rw [size];omega⟩ from
    Fin.ext (congrArg (4*·) (min_eq_left hj))]
  exact chain_keeps x hj

theorem computes (n : ℕ) [NeZero n] :
    (circuit n).Computes interpretation (single (fun x => scan x n)) := by
  intro x
  funext j
  exact chain_last x n

end QGCT.Quantum.Parity
