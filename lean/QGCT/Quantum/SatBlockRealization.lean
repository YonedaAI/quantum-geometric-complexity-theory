module

public import QGCT.Quantum.SatBlockMerge

/-!
# Two parameter families saturating the shared cost tradeoffs
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatBlock

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L k m d g p b s : ℕ} {e : BitString n → BitString L}
    {f h : BooleanFunction n} {η : ℕ → ℕ}
    {S T : Set (BooleanFunction n)} {A B : Finset (Fin n)} {R : List (BooleanFunction n)}
    {P : Program signature L m} {w : Wire L m}

def Dyadic (m : ℕ) := ∃ i : ℕ, m = 2^i

lemma amount_total (C : Circuit signature L 1) (e : BitString n → BitString L) :
    amount C e id = SatBand.totalCost C e ∅ := by
  simp [amount,SatBand.totalCost]

lemma amount_clipped (C : Circuit signature L 1) (e : BitString n → BitString L) (N : ℕ) :
    amount C e (min N) = SatBand.clippedCost C e N ∅ := by
  simp [amount,SatBand.clippedCost]

variable {a : Fin n → Fin L} {H : ℕ}

/-- Balanced caches of b inputs and an unshared outer parity formula
over m cache outputs. -/
theorem direct (ha : ∀ x, e x ∘ a = x) (hb : Dyadic b) (hm : Dyadic m) (hn : 0 < n) (hs : n ≤ m*b) :
    ∃ C : Circuit signature L 1, response C e = parity n ∧ C.size ≤ 4*(m*b) + 2*m^2 ∧
      SatBand.totalCost C e ∅ ≤ 2*(m*b)*b := by
  obtain ⟨j,rfl⟩ := hb
  obtain ⟨k,rfl⟩ := hm
  obtain ⟨C,hC,hs,hp⟩ := (balanced (η:=id) e (fun _ => le_rfl) j).direct ha hn hs
  rw [amount_total] at hp
  refine ⟨C,hC,hs.trans ?_,hp.trans ?_⟩
  · linarith only [Nat.mul_le_mul_left (2^k) (Nat.sub_le (2^j) 1)]
  exact le_of_eq (by ring)

/-- A private formula on m caches forms a group. Publish only its
root, then merge H such groups with shared XORs. -/
theorem clipped (ha : ∀ x, e x ∘ a = x) (hb : Dyadic b) (hm : Dyadic m)
    (hH : Dyadic H) (hn : 0 < n) (hs : n ≤ H*(m*b)) :
    ∃ C : Circuit signature L 1, response C e = parity n ∧ C.size ≤ 4*(H*(m*b)) + 2*H*m^2 + 4*H ∧
      SatBand.clippedCost C e (m*b^2) ∅ ≤ 4*(H*(m*b))*b := by
  obtain ⟨j,rfl⟩ := hb
  obtain ⟨k,rfl⟩ := hm
  obtain ⟨l,rfl⟩ := hH
  let N := 2^k * (2^j)^2
  have ht := balanced (η:=min N) e (fun i => min_le_right _ i) j
  have hu := (ht.group (s:=N) (fun _ => min_le_left _ _) k).bank
    (s:=N) (fun _ => min_le_left _ _) l
  obtain ⟨C,hC,hs,hp⟩ := hu.close ha hn hs
  rw [amount_clipped] at hp
  refine ⟨C,hC,hs.trans ?_,hp.trans ?_⟩
  · linarith only [Nat.mul_le_mul_left (2^l*2^k) (Nat.sub_le (2^j) 1),Nat.sub_le (2^l) 1]
  unfold N
  linarith only [Nat.mul_le_mul_right (2^k*(2^j)^2) (Nat.sub_le (2^l) 1)]


end QGCT.Quantum.SatBlock
