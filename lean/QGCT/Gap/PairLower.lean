module

public import QGCT.Gap.PairReadout

/-!
# A lower bound for actual CSLib programs

Each selected copy contributes four binary gates beyond the
connectivity bound. Selection requires the directional test
only on weight-one and weight-two rows within the chosen
coordinates. Gates may depend on any other coordinates.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {I : Type} {c : I × Vertex ↪ Fin n}

variable {f : Wire n} {p : Program signature n k}

theorem program_lower (hf : f ∈ available interpretation p)
    (hl : f (ground n) = false) (ha : AllInputs f)
    (hn : f ∉ base n) (hz : f ≠ fun _ => false) (hr : Reads (system c) f)
    (S : Finset I) (hp : Checks (rows (restrict c S)) p) :
    n + 4 * S.card ≤ p.cost binaryCost + 1 := by
  have he : normalize f = f := by funext x; simp [normalize,hl]
  obtain ⟨P,ht,hc⟩ := presentation p hp hf (he.symm ▸ hz) (by rwa [he]) (by rwa [he])
  rw [he] at ht
  have hb := blocks ht (hr.restrict S)
  rw [Fintype.card_coe] at hb
  exact hb.trans (Nat.add_le_add_right hc 1)

theorem combined_lower [Nonempty I] (hs : Function.Surjective c)
    (hf : combined c ∈ available interpretation p) (S : Finset I)
    (hp : Checks (rows (restrict c S)) p) :
    n + 4 * S.card ≤ p.cost binaryCost + 1 :=
  program_lower hf (combined_zero c) ((combined_reads c).all hs) ((combined_reads c).nonbase hs)
    (combined_reads c).nonzero (combined_reads c) S hp

def layout (m : ℕ) : Fin m × Vertex ↪ Fin (m*7) := finProdFinEquiv.toEmbedding

def target (m : ℕ) : Wire (m*7) := combined (layout m)

variable {q : Program signature (m*7) k}

theorem target_lower (hm : 0 < m) (hf : target m ∈ available interpretation q)
    (S : Finset (Fin m)) (hp : Checks (rows (restrict (layout m) S)) q) :
    7*m + 4*S.card ≤ q.cost binaryCost + 1 := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  rw [Nat.mul_comm 7 m]
  exact combined_lower finProdFinEquiv.surjective hf S hp

theorem checked_lower (hm : 0 < m) (hf : target m ∈ available interpretation q)
    (hp : Checks (rows (restrict (layout m) univ)) q) :
    11*m ≤ q.cost binaryCost + 1 := by
  have h := target_lower hm hf _ hp
  rw [card_univ,Fintype.card_fin] at h
  omega

end QGCT.Gap.PairTests
