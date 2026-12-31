module

public import QGCT.Catalog.SATParityWitness

/-!
# Uniform lengths of the parity-chain words

Every address costs width(d)+1 raw bits. A three-literal clause
with that width costs 24 times the raw width plus 31 positions in
the actual nested encoding.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Parity

open Matrix

variable {i : ℕ}

def raw (d : ℕ) := width d+1
def unitSize (d : ℕ) := 8*raw d+11
def linkSize (d : ℕ) := 96*raw d+124

def cost (d : ℕ) := 2*unitSize d + d*linkSize d + d*unitSize d

theorem address {a : ℕ} (ha : a < start d) :
    (encNat (start d+a)).length = raw d := by
  exact number_length (d := width d) ⟨a,ha⟩

theorem state_length (hi : i ≤ d) :
    (encNat (parity d i)).length = raw d :=
  address (by have := gap d; omega)

theorem data_length (i : Fin d) :
    (encNat (data d i.val)).length = raw d :=
  address (by have := gap d; omega)

theorem link_length (i : Fin d) (v : Bool) :
    (encCNF (link d i.val v)).length = linkSize d := by
  have h₁ := state_length i.isLt.le
  have h₂ := data_length i
  have h₃ := state_length (i := i.val+1) (show i.val+1 ≤ d from i.isLt)
  simp only [Encoding.encNat_apply] at h₁ h₂ h₃
  simp [encCNF,link,check,h₁,h₂,h₃,linkSize]
  ring

theorem series_length (f : Fin d → CNF ℕ) {r : ℕ}
    (hf : ∀ i, (encCNF (f i)).length = r) : (encCNF (series f)).length = d*r := by
  induction d with
  | zero => simp [series,encCNF]
  | succ d ih =>
    have he : series f = f 0 ++ series (fun i => f i.succ) := by
      simp [series,List.ofFn_succ]
    rw [he,concat,List.length_append,hf,ih (fun i => f i.succ) (fun i => hf _)]
    ring

theorem chain_length (x : BitString d) :
    (encCNF (chain x)).length = 2*unitSize d+d*linkSize d := by
  rw [chain,concat,concat,List.length_append,List.length_append,
    series_length _ (fun i => link_length i (x i)),atom_length,atom_length,
    state_length (Nat.zero_le _),state_length le_rfl]
  unfold unitSize
  ring

theorem entries_length (y : BitString d) :
    (encCNF (entries y)).length = d*unitSize d := by
  exact series_length _ (fun i => by rw [atom_length,data_length]; rfl)

end Parity

end QGCT.Catalog.Split
