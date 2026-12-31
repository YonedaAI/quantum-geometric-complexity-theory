module

public import QGCT.Cycles.LineLayout
public import QGCT.Cycles.LinePadding

/-!
# The optimal cost of an ordered scalar Boolean-input tensor

Arbitrary finite tensor diagrams are compared against a single chain.
Each adjacent spacing is charged the price of the corresponding matrix
rank. The physical network may leave the line inside any pseudometric
ambient space. Powers of two give the exact rounded optimum.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset
open scoped Classical

namespace QGCT.Cycles

namespace Line
open QGCT.TensorPricing

variable {n m k : ℕ} {K : Type*} [Field K] {F : List Bool → K}

variable {P : Type*} [PseudoMetricSpace P] (p : ℕ → P) (g : ℕ → ℝ)

def prices (η : Rate) (F : List Bool → K) (n : ℕ) : Set ℝ :=
  {c | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (G : Diagram V E K n) (a : V → P),
    (∀ i, a (G.port i) = p (i.val+1)) ∧ G.realizes F ∧ c = G.cost η a}

def binaryPrices (F : List Bool → K) (n : ℕ) : Set ℝ :=
  {c | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (G : Diagram V E K n) (a : V → P),
    (∀ i, a (G.port i) = p (i.val+1)) ∧ G.realizes F ∧ G.graph.Binary ∧ c = G.cost logRate a}

theorem optimal_grid (hg : Monotone g) (h : Grid p g n) (η : Rate) (F : List Bool → K) :
    IsLeast (prices p η F n) (weighted g η F n) := by
  constructor
  · exact ⟨_,_,inferInstance,inferInstance,inferInstance,train F n,p ∘ stationIndex,
      station_port p F,train_realizes F n,(train_grid p g hg h η F).symm⟩
  rintro _ ⟨V,E,hV,hE,he,G,a,hp,hf,rfl⟩
  exact G.grid_lower p g a hp hg h η hf

theorem optimal_grid_binary (hg : Monotone g) (h : Grid p g n) (F : List Bool → K) :
    IsLeast (binaryPrices p F n) (weighted g wholeRate F n) := by
  constructor
  · refine ⟨_,_,inferInstance,inferInstance,inferInstance,(train F n).binary,
      p ∘ stationIndex,station_port p F,(train F n).binary_realizes (train_realizes F n),
      fun i => ⟨Nat.clog 2 (width F n i.val),rfl⟩,?_⟩
    rw [Diagram.binary_cost,train_grid p g hg h]
  rintro _ ⟨V,E,hV,hE,he,G,a,hp,hf,hb,rfl⟩
  exact (G.grid_lower p g a hp hg h wholeRate hf).trans_eq (hb.wholeCost_eq_cost a)

theorem optimal_weighted (hg : Monotone g) (η : Rate) (F : List Bool → K) (n : ℕ) :
    IsLeast (prices g η F n) (weighted g η F n) :=
  optimal_grid g g hg (fun _ _ _ _ => Real.dist_eq ..) η F

theorem optimal_linePrice (η : Rate) (F : List Bool → K) (n : ℕ) :
    IsLeast (prices (Nat.cast : ℕ → ℝ) η F n) (price η F n) := by
  rw [← weighted_unit]
  exact optimal_weighted _ (fun _ _ h => Nat.cast_le.mpr h) η F n

theorem optimal_binaryPrice (F : List Bool → K) (n : ℕ) :
    IsLeast (binaryPrices (Nat.cast : ℕ → ℝ) F n) (price wholeRate F n) := by
  rw [← weighted_unit]
  exact optimal_grid_binary _ _ (fun _ _ h => Nat.cast_le.mpr h)
    (fun _ _ _ _ => Real.dist_eq ..) F


end Line

end QGCT.Cycles
