module

public import QGCT.Quantum.SatRetrievalLinear

/-!
# A large family of actual SAT gates under one public value and answer
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatRetrieval

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {P : Finset (Pins C)}
    {A B U : Finset (BitString n)} {K : Type} {ρ : BitString n → K}

variable {J : Type} {σ : BitString n → J} {t q b s r : ℕ}

def coefficient (a : ℕ) := (2*a+1)*156000

def disclosed (e : BitString n → BitString L) (σ : BitString n → J) (x : BitString n) :=
  (σ x,Table L (e x))

variable {γ a : ℕ}

lemma long_enough (hk : 0 < k) (hn : n = 6*k+r) (hr : r < 6)
    (hl : L ≤ 13000*n) : L ≤ 156000*k := by omega

lemma size_scale (hl : 0 < L) (h : L ≤ 156000*k) (hg : C.size ≤ a*L) :
    2*C.size+1 ≤ coefficient a * k := by
  calc
    _ ≤ (2*a+1)*L := by nlinarith only [hl,hg]
    _ ≤ (2*a+1)*(156000*k) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [coefficient,Nat.mul_assoc]

/-- The layout and projection are chosen once, before the circuit,
its extra public information or any quantum memory is specified.
One answer bit is additionally given for free. -/
theorem sat_shatter (hl : 78000 ≤ L) :
    ∃ (n k r : ℕ) (π : Layout n k r) (e : BitString n → BitString L),
      0 < k ∧ n = 6*k+r ∧ r < 6 ∧ L ≤ 13000*n ∧ L ≤ 156000*k ∧ Projection e ∧
      (∀ x, Table L (e x) = parity n x) ∧
      ∀ (a b q : ℕ) (C : Circuit signature L 1) (σ : BitString n → BitString b),
        ComputesSAT C → C.size ≤ a*L → coefficient a ^ 2 ≤ 2^q →
        coefficient a * (b+4) ≤ k →
        ∃ D : Free C e (π.view false) (disclosed e σ),
          L < 156000 * coefficient a * q * D.size ∧
          ∀ (s : ℕ) (V B₀ : Type) [Fintype V] [Fintype B₀] [DecidableEq B₀]
            (P₀ : Memory C n s (Record k r) (BitString b × Bool) V B₀),
            D.Above P₀ (1/3) → D.size ≤ 36*s := by
  obtain ⟨n,hn,e,hp,he⟩ := dense_projection (show 6740 ≤ L by omega)
  obtain ⟨π⟩ := has_layout n
  have hk : 0 < n/6 := by omega
  have hh := long_enough (r:=n%6) hk (by omega) (by omega) hn
  refine ⟨n,n/6,n%6,π,e,hk,by omega,by omega,hn,hh,hp,he,?_⟩
  intro a b q C σ hc hg hq hb
  have hs : Budget (π.view false) (disclosed e σ) (b+1) :=
    global (by simp [BitString,pow_succ])
  obtain ⟨D,hD⟩ := linear π hk hp (hc.response_eq he)
    (size_scale (by omega) hh hg) hq hs hb
  refine ⟨D,?_,fun _ _ _ _ _ _ _ h => D.threshold h⟩
  exact hh.trans_lt ((Nat.mul_lt_mul_of_pos_left hD (by decide : 0 < 156000)).trans_eq
    (by ring))


def fixed (C : Circuit signature L 1) (e : BitString n → BitString L) (S : Finset (Fin C.size))
    (x : BitString n) : ↥S → Bool := fun i => observe C e (.gate i.val) x

/-- First fix the values of any small set of gates, shared or not.
A new independently variable set still survives disjointly. -/
theorem deletion (π : Layout n k r) (hk : 0 < k) (hp : Projection e)
    (hc : response C e = parity n) (hg : 2*C.size+1 ≤ γ*k) (hq : γ^2 ≤ 2^q)
    (S : Finset (Fin C.size)) (hb : γ*(S.card+4) ≤ k) :
    ∃ D : Free C e (π.view false) (disclosed e (fixed C e S)),
      k < γ*q*D.size ∧ Disjoint D.cube.gates S := by
  have hs : Budget (π.view false) (disclosed e (fixed C e S)) (S.card+1) :=
    global (by simp [pow_succ])
  obtain ⟨D,hD⟩ := linear π hk hp hc hg hq hs hb
  refine ⟨D,hD,disjoint_left.mpr fun i hi hiS => ?_⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := (mem_filter.mp (D.cube.varies hi)).2
  have ht := (in_fiber.mp hx).2.trans (in_fiber.mp hy).2.symm
  exact hxy (congrFun (congrArg Prod.fst ht) ⟨i,hiS⟩)

end QGCT.Quantum.SatRetrieval
