module

public import QGCT.Quantum.SatRetrievalSupport
public import QGCT.Quantum.CommunicationRandomAccess

/-!
# One entanglement-assisted message with random access to reused gates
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

variable {V B₀ : Type} [Fintype V] [Fintype B₀] [DecidableEq B₀]

/-- Arbitrarily entangled one-way memory for the shared values. The
entire code, private resources and readout may depend on the public
value and helper label. A query names an actual gate in the DAG. -/
abbrev Memory (C : Circuit signature L 1) (n s : ℕ) (I J V B₀ : Type)
    [Fintype V] [Fintype B₀] [DecidableEq B₀] :=
  I → J → OneWay (BitString n) (Fin C.size) V (BitString s) B₀

variable {P₀ : Memory C n s I J V B₀}

def Reliable (e : BitString n → BitString L) (θ : BitString n → I) (σ : BitString n → J)
    (P₀ : Memory C n s I J V B₀) :=
  ∀ x g, g ∈ shared C →
    2/3 ≤ (P₀ (θ x) (σ x)).success x g (observe C e (.gate g) x)

namespace Free

variable (D : Free C e θ σ)

def score (P₀ : Memory C n s I J V B₀) :=
  ∑ d, ∑ i : ↥D.cube.gates,
    (P₀ D.publicValue D.helper).success (D.cube.row d) i.val (d i)

def Above (P₀ : Memory C n s I J V B₀) (δ : ℝ) :=
  (Fintype.card (↥D.cube.gates → Bool) : ℝ) * D.size * ((1+δ)/2) ≤ D.score P₀

theorem bias {δ : ℝ} (hδ : 0 ≤ δ) (h : D.Above P₀ δ) :
    δ^2 * D.size ≤ 4*(s:ℝ) := by
  have he : Fintype.card ↥D.cube.gates = D.size := Fintype.card_coe _
  rw [← he]
  refine (P₀ D.publicValue D.helper).average_access_bias_bound D.cube.row
    Subtype.val hδ ?_
  rw [he]
  exact h

theorem threshold (h : D.Above P₀ (1/3)) : D.size ≤ 36*s := by
  have hu := D.bias (by norm_num) h
  exact_mod_cast (show (D.size:ℝ) ≤ 36*s by linarith)

theorem accurate (h : Reliable e θ σ P₀) : D.Above P₀ (1/3) := by
  refine le_trans ?_ (sum_le_sum (s:=univ) (fun d _ =>
    sum_le_sum (s:=univ) (fun i _ => show (2:ℝ)/3 ≤
      (P₀ D.publicValue D.helper).success (D.cube.row d) i.val (d i) from ?_)))
  · simp only [sum_const,card_univ,nsmul_eq_mul]
    rw [Fintype.card_coe,size]
    apply le_of_eq
    ring
  have hn := h (D.cube.row d) i.val (D.cube.reused i.property)
  obtain ⟨hx,hy⟩ := in_fiber.mp (D.cube.inside d)
  rwa [hx,hy,D.cube.answer] at hn

end Free


variable [Fintype I]

theorem memory_cap (hb : Budget θ σ b) (hn : Narrow C e θ σ t q)
    (ht : q*(36*s) ≤ t) (hr : Reliable e θ σ P₀) :
    conditional (record C e (signals C)) θ ≤ (↑(2*t+b):ℝ) :=
  cap hb hn fun D => (Nat.mul_le_mul_left _ (D.threshold (D.accurate hr))).trans ht

/-- The same cell and representatives witness failure on average
for every small code, even if tailored to that particular test. -/
theorem blind (hb : Budget θ σ b) (hn : Narrow C e θ σ t q)
    (ht : q*(36*s) ≤ t)
    (hc : (↑(2*t+b):ℝ) < conditional (record C e (signals C)) θ) :
    ∃ D : Free C e θ σ, t < q*D.size ∧ ∀ (V B₀ : Type) [Fintype V] [Fintype B₀]
      [DecidableEq B₀] (P₀ : Memory C n s I J V B₀), ¬D.Above P₀ (1/3) := by
  obtain ⟨D,hD⟩ := extract hb hn hc
  exact ⟨D,hD,fun _ _ _ _ _ _ hu => hD.not_ge
    ((Nat.mul_le_mul_left _ (D.threshold hu)).trans ht)⟩

end QGCT.Quantum.SatRetrieval
