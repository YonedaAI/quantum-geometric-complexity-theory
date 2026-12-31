module

public import QGCT.Quantum.SatBlockForest

/-!
# Combining many cached groups with bounded additional charges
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

private lemma plus (b g k : ℕ) :
    2*(2^k*g+(2^k-1)*b)+b = 2^(k+1)*g+(2^(k+1)-1)*b := by
  have ht : 1 ≤ 2^k := one_le_pow₀ (by norm_num)
  have hh : 2*(2^k-1)+1 = 2^(k+1)-1 := by rw [pow_succ]; omega
  rw [← hh,pow_succ]
  ring

theorem Cached.bank (hc : Cached e η b g p) (hη : ∀ i, η i ≤ s) (k : ℕ) :
    Cached e η (2^k*b) (2^k*g+(2^k-1)*4) (2^k*p+(2^k-1)*s) := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    have hh := ih.double (s:=s) (fun _ _ => hη _)
    rw [plus 4,plus s,← mul_assoc,← pow_succ' 2 k] at hh
    exact hh

theorem Cached.close {a : Fin n → Fin L} (hc : Cached e η b g p) (ha : ∀ x, e x ∘ a = x)
    (hn : 0 < n) (hb : n ≤ b) :
    ∃ C : Circuit signature L 1,
      response C e = parity n ∧ C.size ≤ g ∧ amount C e η ≤ p := by
  obtain ⟨T,_,hf,ht⟩ := hc Set.Subset.rfl (start ha η)
    (show Fits (univ : Finset (Fin n)) b by simpa [Fits] using And.intro hn hb)
  simpa only [Nat.zero_add,parity] using (ht.load hf).finish

theorem Cached.direct {a : Fin n → Fin L} (hc : Cached e η b g p)
    (ha : ∀ x, e x ∘ a = x) (hn : 0 < n) (hb : n ≤ 2^k*b) :
    ∃ C : Circuit signature L 1, response C e = parity n ∧
      C.size ≤ 2^k*g+2*(2^k)^2 ∧ amount C e η ≤ 2^k*p := by
  obtain ⟨T,_,ht⟩ := hc.emit Set.Subset.rfl (start ha η)
    (show Fits (univ : Finset (Fin n)) (2^k*b) by simpa [Fits] using And.intro hn hb)
  simpa only [Nat.zero_add,parity] using ht.finish


end QGCT.Quantum.SatBlock
