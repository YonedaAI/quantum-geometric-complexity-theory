module

public import CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime
public import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
public import CslibFrontier.Computability.Complexity.Classes.NP
public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Computability.Circuit.FanIn
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Nat.Size
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier

/-! Trusted statement only. No part of the proof library imports this file. -/
@[expose] public section
noncomputable section
set_option autoImplicit false

namespace YonedaAI
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Filter
open scoped Classical

theorem sat_transfer (K : Type*) [Field K] :
    P encBits ≠ NP encBits ↔
    Tendsto (fun n : ℕ =>
      (Matrix.of (fun i j : Fin (n+1) =>
        if ∃ a : Fin i.val, ∀ x : List Bool, x.length ≤ j.val →
            (pIndexed (a.val,x) = true ↔ cnfDecoder.decode x ∈ SAT)
        then (1 : K) else 0)).rank) atTop atTop := by
  sorry

theorem finite_catalog (i : ℕ) (hi : i+1 < 2^161) :
    ∃ x : List Bool, x.length ≤ 4 ∧
      ¬ (pIndexed (i,x) = true ↔ cnfDecoder.decode x ∈ SAT) := by
  sorry

theorem finite_rank (K : Type*) [Field K] :
    ∀ᶠ n : ℕ in atTop, 3 ≤
      (Matrix.of (fun i j : Fin (n+1) =>
        if ∃ a : Fin i.val, ∀ x : List Bool, x.length ≤ j.val →
            (pIndexed (a.val,x) = true ↔ cnfDecoder.decode x ∈ SAT)
        then (1 : K) else 0)).rank := by
  sorry

theorem witness_packing :
    P encBits ≠ NP encBits ↔
    ∀ f : List Bool → Bool, ComputableInPolyTime f encBits encBool →
    ∀ a d N : ℕ, ∃ n ≥ N, ∃ r > a*(n+1)^d, ∃ (y : List Bool) (x : Fin r → List Bool),
      y.length = n ∧ (∀ i, (x i).length = n) ∧
      cnfDecoder.decode y ∉ SAT ∧ (∀ i, cnfDecoder.decode (x i) ∈ SAT) ∧
      (∀ i, f (x i) = f y) ∧
      ∀ (i j : Fin r) (w : Fin n → Bool),
        SAT.verifier (cnfDecoder.decode (x i), List.ofFn w) = true →
        SAT.verifier (cnfDecoder.decode (x j), List.ofFn w) = true → i = j := by
  sorry

/-- Coordinate numbers in the trusted statement are zero-based. -/
theorem three_swaps (E : ℕ → ℕ → Prop) :
    (∀ f : List Bool → Bool, ComputableInPolyTime f encBits encBool →
     ∃ u v w : List Bool,
       let i := u.length
       let j := i+1+v.length
       let x := u ++ false :: (v ++ true :: w)
       let y := u ++ true :: (v ++ false :: w)
       ((i = 7 ∧ j = 15) ∨ (i = 15 ∧ j = 23) ∨ (i = 7 ∧ j = 23)) ∧
       E i j ∧ cnfDecoder.decode x ∈ SAT ∧ cnfDecoder.decode y ∉ SAT ∧ f x = f y) ↔
    P encBits ≠ NP encBits ∧ E 7 15 ∧ E 15 23 ∧ E 7 23 := by
  sorry

theorem circuit_lower (m : ℕ) (hm : 254 ≤ m) :
    2*m-142 ≤ Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single (fun x : Fin m → Bool => decide (cnfDecoder.decode (List.ofFn x) ∈ SAT))) := by
  sorry

set_option exponentiation.threshold 500 in
theorem extended_catalog (i : ℕ) (hi : i+1 < 2^397) :
    ∃ x : List Bool, x.length ≤ 5862 ∧
      ¬ (pIndexed (i,x) = true ↔ cnfDecoder.decode x ∈ SAT) := by
  sorry

theorem fourth_rank (K : Type*) [Field K] :
    ∀ᶠ n : ℕ in atTop, 4 ≤
      (Matrix.of (fun i j : Fin (n+1) =>
        if ∃ a : Fin i.val, ∀ x : List Bool, x.length ≤ j.val →
            (pIndexed (a.val,x) = true ↔ cnfDecoder.decode x ∈ SAT)
        then (1 : K) else 0)).rank := by
  sorry

theorem circuit_ratio (m : ℕ) :
    2*m + m/125 - 311 ≤ Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single (fun x : Fin m → Bool => decide (cnfDecoder.decode (List.ofFn x) ∈ SAT))) := by
  sorry

theorem circuit_rate (m : ℕ) :
    2*m + m/37 - 72 ≤ Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single (fun x : Fin m → Bool => decide (cnfDecoder.decode (List.ofFn x) ∈ SAT))) := by
  sorry

open scoped RealInnerProductSpace BigOperators in
theorem walsh_minimum (d r : ℕ) (B : ℝ) (hr : r ≤ 2^(d+d)) (hp : 0 < r) (hb : 0 ≤ B) :
    let X := Fin (d+d) → Bool
    let N := (2:ℝ)^(d+d)
    let θ := min (B*2^d/r) 1
    IsLeast {e : ℝ | ∃ A : Matrix X X ℝ, A.rank ≤ r ∧
      (∃ (S : Type) (_ : Fintype S) (u v : X → EuclideanSpace ℝ S),
        (∀ i j, ⟪u i, v j⟫ = A i j) ∧
        (∀ i, ‖u i‖^2 ≤ B) ∧ (∀ j, ‖v j‖^2 ≤ B)) ∧
      ∑ j, ∑ i, ((if i ⬝ᵥ j then (-1 : ℝ) else 1) - A i j)^2 = e}
      (N^2 - N*r*(2*θ-θ^2)) := by
  sorry

open scoped RealInnerProductSpace in
theorem euclidean_compression {I J S : Type} [Fintype I] [Fintype S]
    (A : Matrix I J ℝ) (u : I → EuclideanSpace ℝ S) (v : J → EuclideanSpace ℝ S)
    (h : ∀ i j, ⟪u i,v j⟫ = A i j) :
    ∃ (x : I → EuclideanSpace ℝ (Fin A.rank)) (y : J → EuclideanSpace ℝ (Fin A.rank)),
    (∀ i j, ⟪x i,y j⟫ = A i j) ∧ (∀ i, ‖x i‖^2 ≤ ‖u i‖^2) ∧ (∀ j, ‖y j‖^2 ≤ ‖v j‖^2) := by
  sorry

open scoped RealInnerProductSpace BigOperators in
theorem real_walsh_frontier (d r : ℕ) (B : ℝ) (hr : r ≤ 2^d) (hp : 0 < r)
    (hb : 0 < B) (hu : B * Real.sqrt (2^d) ≤ r) :
    let X := Fin d → Bool
    let N := (2:ℝ)^d
    let θ := B * Real.sqrt N / r
    ∃ t, IsLeast {e : ℝ | ∃ A : Matrix X X ℝ, A.rank ≤ r ∧
      (∃ (S : Type) (_ : Fintype S) (u v : X → EuclideanSpace ℝ S),
        (∀ i j, ⟪u i,v j⟫ = A i j) ∧
        (∀ i, ‖u i‖^2 ≤ B) ∧ (∀ j, ‖v j‖^2 ≤ B)) ∧
      ∑ j, ∑ i, ((if i ⬝ᵥ j then (-1 : ℝ) else 1) - A i j)^2 = e} t ∧
      (t = N^2 - N*r*(2*θ-θ^2) ↔ Even d ∨ (r ≠ 1 ∧ r+1 ≠ 2^d)) := by
  sorry

open scoped InnerProductSpace BigOperators in
theorem complex_walsh_minimum (d r : ℕ) (B : ℝ) (hr : r ≤ 2^d) (hp : 0 < r) (hb : 0 ≤ B) :
    let X := Fin d → Bool
    let N := (2:ℝ)^d
    let θ := min (B * Real.sqrt N / r) 1
    IsLeast {e : ℝ | ∃ A : Matrix X X ℂ, A.rank ≤ r ∧
      (∃ (S : Type) (_ : Fintype S) (u v : X → EuclideanSpace ℂ S),
        (∀ i j, ⟪u i,v j⟫_ℂ = A i j) ∧
        (∀ i, ‖u i‖^2 ≤ B) ∧ (∀ j, ‖v j‖^2 ≤ B)) ∧
      ∑ j, ∑ i, ‖((if i ⬝ᵥ j then (-1 : ℝ) else 1):ℂ) - A i j‖^2 = e}
      (N^2 - N*r*(2*θ-θ^2)) := by
  sorry

open Cslib.Logic.PL in
theorem deletion_bursts :
    P encBits ≠ NP encBits ↔
    let φ := fun x : List Bool => cnfDecoder.decode x
    let leaf := fun x : List Bool => CNF.eval
      (fun v => (φ x).any fun D => D.any fun a => (a.1 == v) && a.2) (φ x)
    let cut := fun x y : List Bool =>
      ∃ l w r : List Bool, w ≠ [] ∧ x = l ++ w ++ r ∧ y = l ++ r
    let split := fun x y z : List Bool => cut x y ∧ cut x z ∧
      ∃ (u v : CNF ℕ) (a b : Literal ℕ) (s : Clause ℕ),
        φ x = u ++ (a :: b :: s) :: v ∧
        φ y = u ++ (b :: s) :: v ∧ φ z = u ++ (a :: s) :: v
    let f := fun i x => pIndexed (i,x) = true
    let bad := fun i x =>
      ((∀ D ∈ φ x, D.length ≤ 1) ∧ ¬(f i x ↔ leaf x = true)) ∨
      ∃ y z, split x y z ∧ ¬(f i x ↔ f i y ∨ f i z)
    let A := fun i c n : ℕ =>
      ((Finset.univ.image fun z : Fin n → Bool => List.ofFn z).filter fun x =>
        ((φ x).length = c ∧ 0 < (φ x).vars.length) ∧ bad i x).card
    ∀ i N : ℕ, ∃ c > N, ∃ p q : ℕ, c ≤ p ∧ p < q ∧
      ∀ d : ℕ, 2^d ≤ A i c (p+4*d) + A i c (q+4*d) := by
  sorry

open scoped RealInnerProductSpace BigOperators in
theorem walsh_penalty (d r : ℕ) (b : ℝ) (hd : Odd d) (h3 : 3 ≤ d)
    (hr : r = 1 ∨ r+1 = 2^d) (hp : 0 < r) (hb : 0 ≤ b) :
    let I := Fin d → Bool
    let m := (2:ℝ)^d
    let t := min (b * Real.sqrt m / r) 1
    ∀ M : Matrix I I ℝ, M.rank ≤ r →
      (∃ (S : Type) (_ : Fintype S) (x y : I → EuclideanSpace ℝ S),
        (∀ i j, ⟪x i,y j⟫ = M i j) ∧
        (∀ i, ‖x i‖^2 ≤ b) ∧ (∀ j, ‖y j‖^2 ≤ b)) →
      (max 0 (t * Real.sqrt ((r:ℝ)^2 + 1/m^2) - b * Real.sqrt m))^2 ≤
        (∑ j, ∑ i, ((if i ⬝ᵥ j then (-1 : ℝ) else 1) - M i j)^2) -
          (m^2 - m*r*(2*t-t^2)) := by
  sorry

theorem support_count (L : ℕ) (hL : 2116 ≤ L) :
    let count := (Finset.univ.image (fun x : Fin L → Bool =>
      (cnfDecoder.decode (List.ofFn x)).vars.toFinset)).card
    (L:ℝ)/8 + (9/184) * Real.sqrt L - 63/2 ≤ Real.logb 2 count ∧
      Real.logb 2 count ≤ (L:ℝ)/8 + (1+2*Real.sqrt (L/8)) / Real.log 2 := by
  sorry

open Cslib.Circuits Cslib.Logic.PL in
theorem unit_support_density {m : ℕ} {sig : Signature}
    (D : Circuit sig m 1) (I : Interpretation sig Bool)
    (_ : D.FanInAtMost 2) (_ : 431 ≤ m) (_ : D.size + 426 ≤ m) :
    let valid := fun x : Fin m → Bool =>
      ∃ φ : CNF ℕ, List.ofFn x = encCNF φ ∧ ∀ clause ∈ φ, List.length clause = 1
    let vars := fun x : Fin m → Bool => (cnfDecoder.decode (List.ofFn x)).vars.toFinset
    let mistakes := Finset.univ.filter fun x : Fin m → Bool =>
      valid x ∧ ¬ (D.eval I x 0 = true ↔ cnfDecoder.decode (List.ofFn x) ∈ SAT)
    let largest := (mistakes.powerset.filter fun family =>
      ∀ u ∈ family, ∀ v ∈ family, vars u ⊆ vars v → u = v).sup Finset.card
    ((Finset.univ.filter valid).image vars).card ≤ 2^118 * (m+19)^3 * (m+1)^4 * largest := by
  sorry

theorem name_overhead (L : ℕ) (S : Finset ℕ) :
    let cost := ∑ v ∈ S, (8 * v.size + 1)
    S ∈ Finset.univ.image (fun x : Fin L → Bool =>
      (cnfDecoder.decode (List.ofFn x)).vars.toFinset) ↔
      cost ≤ L+1 ∧ (0 ∈ S → cost ≤ L ∧ 2 ≤ L) := by
  sorry

open Cslib.Logic.PL in
theorem support_growth :
    let vars := fun (L : ℕ) (x : Fin L → Bool) =>
      (cnfDecoder.decode (List.ofFn x)).vars.toFinset
    let total := fun L => (Finset.univ.image (vars L)).card
    let units := fun L => ((Finset.univ.filter fun x : Fin L → Bool =>
      ∃ F : CNF ℕ, List.ofFn x = encCNF F ∧ ∀ d ∈ F, List.length d = 1).image (vars L)).card
    let a := fun c : ℕ => 2 * (Real.exp (-(c:ℝ) * Real.log 2 / 16) / 4) / Real.log 2
    Tendsto (fun L : ℕ => (Real.logb 2 (total L) - L/8) / Real.sqrt L) atTop (nhds (a 1)) ∧
    Tendsto (fun L : ℕ => (Real.logb 2 (units L) - L/8) / Real.sqrt L) atTop (nhds (a 11)) ∧
    a 11 < a 1 := by
  sorry

open Cslib.Circuits Cslib.Logic.PL in
theorem error_growth {σ : ℕ → Signature} (C : ∀ L : ℕ, Circuit (σ L) L 1)
    (B : ∀ L, Interpretation (σ L) Bool)
    (h : ∀ᶠ L in atTop, (C L).FanInAtMost 2 ∧ (C L).size + 426 ≤ L) :
    let units := fun (L : ℕ) (x : Fin L → Bool) =>
      ∃ F : CNF ℕ, List.ofFn x = encCNF F ∧ ∀ d ∈ F, List.length d = 1
    let vars := fun (L : ℕ) (x : Fin L → Bool) =>
      (cnfDecoder.decode (List.ofFn x)).vars.toFinset
    let bad := fun L => Finset.univ.filter fun x : Fin L → Bool =>
      units L x ∧ ¬ ((C L).eval (B L) x 0 = true ↔ cnfDecoder.decode (List.ofFn x) ∈ SAT)
    let width := fun L => ((bad L).powerset.filter fun U =>
      ∀ x ∈ U, ∀ y ∈ U, vars L x ⊆ vars L y → x = y).sup Finset.card
    Tendsto (fun L : ℕ => (Real.logb 2 (width L) - L/8) / Real.sqrt L)
      atTop (nhds (2 * (Real.exp (-(11:ℝ) * Real.log 2 / 16) / 4) / Real.log 2)) := by
  sorry

open Cslib.Circuits Cslib.Logic.PL in
theorem error_profile {σ : ℕ → Signature} (C : ∀ L : ℕ, Circuit (σ L) L 1)
    (B : ∀ L, Interpretation (σ L) Bool)
    (h : ∀ᶠ L in atTop, (C L).FanInAtMost 2 ∧ (C L).size + 426 ≤ L) :
    let bad := fun L => Finset.univ.filter fun x : Fin L → Bool =>
      (∃ F : CNF ℕ, List.ofFn x = encCNF F ∧ ∀ d ∈ F, List.length d = 1) ∧
      ¬ ((C L).eval (B L) x 0 = true ↔ cnfDecoder.decode (List.ofFn x) ∈ SAT)
    let errors := fun L => (bad L).image (fun x =>
      (cnfDecoder.decode (List.ofFn x)).vars.toFinset)
    let a := Real.exp (-((11:ℕ):ℝ) * Real.log 2 / 16) / 4
    let gap := fun (L : ℕ) (x : ℝ) (S : Finset ℕ) =>
      |((S.filter fun v => ⌊x * Real.sqrt L⌋₊ < v.size).card : ℝ) / Real.sqrt L -
        a * Real.exp (-(8 * a) * x)|
    ∀ x : ℝ, 0 ≤ x → ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ᶠ L in atTop,
      (((errors L).filter fun S => δ ≤ gap L x S).card:ℝ) ≤
        (errors L).card * Real.exp (-η * Real.sqrt L) := by
  sorry

open scoped ComplexOrder in
theorem parity_price (F : Finset (Finset ℕ)) (b : ℝ) (hp : 0 ≤ b) (hb : b ≤ 1) :
    let expenses := fun F : Finset (Finset ℕ) =>
      let J := ↥(F.biUnion id) → Bool
      let z := fun (q : J) (S : ↥F) => ∏ i : ↥(F.biUnion id),
        if i.val ∈ S.val ∧ q i = true then (-1:ℝ) else 1
      {n : ℕ | ∃ (A : Type) (_ : Fintype A) (label : ↥F → A) (D : A → Type)
          (_ : ∀ k, Fintype (D k)) (_ : ∀ k, DecidableEq (D k))
          (ρ : ∀ i, Matrix (D (label i)) (D (label i)) ℂ)
          (P : J → ∀ k, Matrix (D k) (D k) ℂ),
        (∀ i, (ρ i).PosSemidef ∧ (ρ i).trace = 1) ∧
        (∀ j k, (P j k).PosSemidef ∧ (1 - P j k).PosSemidef) ∧
        b * Fintype.card (↥F) * Fintype.card J ≤
          ∑ j, ∑ i, z j i * (2 * (ρ i * P j (label i)).trace.re - 1) ∧
        n = ∑ k, Fintype.card (D k)}
    IsLeast (expenses F) (sInf (expenses F)) ∧
      b^2 * F.card ≤ ((sInf (expenses F) : ℕ) : ℝ) ∧ sInf (expenses F) ≤ F.card := by
  sorry

open scoped ComplexOrder in
open Cslib.Circuits Cslib.Logic.PL in
theorem typical_boundary {σ : ℕ → Signature} (C : ∀ L : ℕ, Circuit (σ L) L 1)
    (B : ∀ L, Interpretation (σ L) Bool)
    (h : ∀ᶠ L in atTop, (C L).FanInAtMost 2 ∧ (C L).size + 426 ≤ L)
    (X : Finset ℝ) (hx : ∀ x ∈ X, 0 ≤ x) (δ b : ℝ)
    (hd : 0 < δ) (hp : 0 < b) (hb : b ≤ 1) :
    let bad := fun L => Finset.univ.filter fun x : Fin L → Bool =>
      (∃ F : CNF ℕ, List.ofFn x = encCNF F ∧ ∀ d ∈ F, List.length d = 1) ∧
      ¬ ((C L).eval (B L) x 0 = true ↔ cnfDecoder.decode (List.ofFn x) ∈ SAT)
    let errors := fun L => (bad L).image (fun x =>
      (cnfDecoder.decode (List.ofFn x)).vars.toFinset)
    let a := Real.exp (-((11:ℕ):ℝ) * Real.log 2 / 16) / 4
    let gap := fun (L : ℕ) (x : ℝ) (S : Finset ℕ) =>
      |((S.filter fun v => ⌊x * Real.sqrt L⌋₊ < v.size).card : ℝ) / Real.sqrt L -
        a * Real.exp (-(8 * a) * x)|
    let typical := fun L => (errors L).filter fun S => ∀ x ∈ X, gap L x S < δ
    let expenses := fun F : Finset (Finset ℕ) =>
      let J := ↥(F.biUnion id) → Bool
      let z := fun (q : J) (S : ↥F) => ∏ i : ↥(F.biUnion id),
        if i.val ∈ S.val ∧ q i = true then (-1:ℝ) else 1
      {n : ℕ | ∃ (A : Type) (_ : Fintype A) (label : ↥F → A) (D : A → Type)
          (_ : ∀ k, Fintype (D k)) (_ : ∀ k, DecidableEq (D k))
          (ρ : ∀ i, Matrix (D (label i)) (D (label i)) ℂ)
          (P : J → ∀ k, Matrix (D k) (D k) ℂ),
        (∀ i, (ρ i).PosSemidef ∧ (ρ i).trace = 1) ∧
        (∀ j k, (P j k).PosSemidef ∧ (1 - P j k).PosSemidef) ∧
        b * Fintype.card (↥F) * Fintype.card J ≤
          ∑ j, ∑ i, z j i * (2 * (ρ i * P j (label i)).trace.re - 1) ∧
        n = ∑ k, Fintype.card (D k)}
    Tendsto (fun L : ℕ => (Real.logb 2 (sInf (expenses (typical L)) : ℕ) - L/8) / Real.sqrt L)
      atTop (nhds (2 * a / Real.log 2)) := by
  sorry

end YonedaAI
