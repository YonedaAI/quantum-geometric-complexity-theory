module

public import QGCT.Quantum.SatTrailRates

/-!
# Resolution profiles on every parity projection
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrail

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
    {A B U : Finset (BitString n)} {K : Type}

variable {J : Type} {σ : BitString n → J} {t q b s r : ℕ}

open SatConditional

variable {x y : BitString n} {u : Pins C}
    {F T₁ T₂ : BitString n → Finset (Pins C)}

def ones (n : ℕ) := fun _ : BitString n => (1:ℝ)

def depth (C : Circuit signature L 1) (F : BitString n → Finset (Pins C)) :=
  lengthSum C (ones n) univ F / energy (ones n) univ

def average (C : Circuit signature L 1) (e : BitString n → BitString L)
    (F : BitString n → Finset (Pins C)) :=
  expense C e (ones n) univ F / energy (ones n) univ

lemma unit_mass (n : ℕ) : energy (ones n) univ = (2:ℝ)^n := by
  simp [ones,energy]

lemma unit_pos (n : ℕ) : 0 < energy (ones n) univ := (unit_mass n).symm ▸ (by positivity)

lemma depth_nonneg : 0 ≤ depth C F := div_nonneg length_nonneg (unit_pos _).le
lemma average_nonneg : 0 ≤ average C e F := div_nonneg expense_nonneg (unit_pos _).le

lemma parity_witness (hg : response C e = parity n) :
    ∃ W, Witness W (ones n) ∧ Separates C e W ∧
      n * energy (ones n) univ ≤ rectangle W univ univ := by
  let U := SatNeighbor.mask (parity n) (fun _ => ())
  have hw : Capacity U := ⟨mask_nonneg _ _,mask_symm _ _,
    projection_budget (e:=id) (fun i => Or.inr ⟨i,fun _ => rfl⟩) _ _⟩
  refine ⟨scaleBy U (ones n),scaled_witness hw _,?_,?_⟩
  · intro x y h
    rw [hg]
    exact (mask_ne.mp (left_ne_zero_of_mul h)).2.1
  have hv : (n:ℝ) ≤ drift (parity n) := parity_sensitivity n
  have hh : drift (parity n) * 2^n ≤ mass U := by
    simpa using (mask_mass (parity n) (fun _ => ()))
  rw [unit_mass]
  simpa only [rectangle,scaleBy,ones,one_mul,mul_one,mass] using
    (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (2:ℝ)^n)).trans hh

theorem Schedule.parity_cost (hf : Schedule C e R t univ F) (hp : Projection e)
    (ht : 1 ≤ t) (hg : response C e = parity n) :
    (n:ℝ)^2 ≤ average C e F * (1 + depth C F) := by
  obtain ⟨W,hw,ho,hm⟩ := parity_witness hg
  have hx := hf.count hp ht hw ho
  have he := unit_pos n
  have hu := (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) he.le) hm 2).trans hx
  rw [mul_pow] at hu
  rw [average,depth,one_add_div he.ne',div_mul_div_comm,← sq,le_div_iff₀ (by positivity)]
  exact hu

theorem Schedule.average_all (hf : Schedule C e univ t univ F)
    (hp : Projection e) (ht : 1 ≤ t) :
    average C e F ≤ (1 + 2 * depth C F) * t := by
  have he := unit_pos n
  rw [average,depth,div_le_iff₀ he]
  have h := hf.expense_all hp ht (ones n)
  refine h.trans_eq ?_
  field_simp
  ring

theorem Schedule.average_shared (hf : Schedule C e (signals C) t univ F)
    (hp : Projection e) (ht : 1 ≤ t) :
    average C e F + depth C F * t ≤ cap C e univ t := by
  rw [average,depth,div_mul_eq_mul_div,← add_div,div_le_iff₀ (unit_pos _),
    mul_comm (cap C e univ t:ℝ)]
  exact hf.expense_shared hp ht _


end QGCT.Quantum.SatTrail
