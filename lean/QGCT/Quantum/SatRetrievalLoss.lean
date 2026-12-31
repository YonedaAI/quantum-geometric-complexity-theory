module

public import QGCT.Quantum.SatRetrievalMemory

/-!
# Input-dependent exceptions to quantum recovery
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

variable {P₀ : Memory C n s I J V B₀} {u : ℕ}

/-- Total deficit against 2/3, measured on *one* input and summed
over the reused gates. Surplus accuracy on other gates is discarded. -/
def shortfall (e : BitString n → BitString L) (θ : BitString n → I) (σ : BitString n → J)
    (P₀ : Memory C n s I J V B₀) (x : BitString n) (g : Fin C.size) :=
  max 0 (2/3 - (P₀ (θ x) (σ x)).success x g (observe C e (.gate g) x))

/-- Badly retrieved gates can be different at every input. -/
def Lossy (e : BitString n → BitString L) (θ : BitString n → I) (σ : BitString n → J)
    (P₀ : Memory C n s I J V B₀) (u : ℕ) :=
  ∀ x, (∑ g ∈ shared C, shortfall e θ σ P₀ x g) ≤ u

namespace Free

variable (D : Free C e θ σ)

lemma row_loss (hl : Lossy e θ σ P₀ u) (d : ↥D.cube.gates → Bool) :
    D.size * ((2:ℝ)/3) - u ≤ ∑ i : ↥D.cube.gates,
      (P₀ D.publicValue D.helper).success (D.cube.row d) i.val (d i) := by
  let x := D.cube.row d
  have hs := (sum_le_sum_of_subset_of_nonneg D.cube.reused
    (f:=shortfall e θ σ P₀ x) (fun _ _ _ => le_max_left _ _)).trans (hl x)
  rw [← sum_attach] at hs
  have ht (i : ↥D.cube.gates) : 2/3 -
      (P₀ D.publicValue D.helper).success x i.val (d i) ≤ shortfall e θ σ P₀ x i.val := by
    obtain ⟨hx,hy⟩ := in_fiber.mp (D.cube.inside d)
    unfold shortfall x
    rw [hx,hy,D.cube.answer]
    exact le_max_right _ _
  have hu := (sum_le_sum (s:=D.cube.gates.attach) (fun i _ => ht i)).trans hs
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_attach] at hu
  exact sub_le_comm.mp hu

theorem lossy (hl : Lossy e θ σ P₀ u) : D.size ≤ max (144*s) (12*u) := by
  by_cases h : D.size ≤ 12*u
  · exact le_max_of_le_right h
  have hp : D.Above P₀ (1/6) := by
    refine le_trans ?_ (sum_le_sum (s:=univ) (fun d _ => D.row_loss hl d))
    rw [sum_const,nsmul_eq_mul,card_univ,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have : 12*(u:ℝ) ≤ D.size := by exact_mod_cast le_of_not_ge h
    linarith
  have hu := D.bias (by norm_num) hp
  apply le_max_of_le_left
  exact_mod_cast (show (D.size:ℝ) ≤ 144*s by linarith)

end Free

variable [Fintype I]

theorem lossy_cap (hb : Budget θ σ b) (hn : Narrow C e θ σ t q)
    (ht : q * max (144*s) (12*u) ≤ t) (hl : Lossy e θ σ P₀ u) :
    conditional (record C e (signals C)) θ ≤ (↑(2*t+b):ℝ) :=
  cap hb hn fun D => (Nat.mul_le_mul_left _ (D.lossy hl)).trans ht


end QGCT.Quantum.SatRetrieval
