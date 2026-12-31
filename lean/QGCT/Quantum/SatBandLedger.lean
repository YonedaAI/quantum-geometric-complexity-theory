module

public import QGCT.Quantum.SatBandYoung

/-!
# Exact accumulation over the true request history
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatBand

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

open SatConditional SatTrail SatContrast

variable {x y : BitString n} {u : Pins C}
    {F T₁ T₂ : BitString n → Finset (Pins C)}

variable {z a : ℕ}

def ledger (C : Circuit signature L 1) (e : BitString n → BitString L)
    (p : BitString n → ℝ) (A : Finset (BitString n)) (F : BitString n → Finset (Pins C)) (v : ℝ) :=
  levy C p (fun u x => localPrice v (localSize C e A (F x) x u) (scoreAt C e p A (F x) x u)) A F

lemma ledger_step (hw : First C e t A F w) (p : BitString n → ℝ) (v : ℝ) :
    ledger C e p A F v = ledger C e p (side C e A w true) (rest F w) v +
      ledger C e p (side C e A w false) (rest F w) v +
        energy p A * localPrice v (least C e w A) (uncertainty C e p A w) := by
  let f := fun u x => localPrice v (localSize C e A (F x) x u) (scoreAt C e p A (F x) x u)
  have hs (a) : levy C p f (side C e A w a) (rest F w) =
      ledger C e p (side C e A w a) (rest F w) v := by
    refine sum_congr rfl fun x hx => congrArg _ (sum_congr rfl fun u hu => ?_)
    have ha := (side_eq hx).1
    simp only [f,localSize,scoreAt,rest,history_step hx (hw.chosen x ha) (hw.strict ha hu)]
  unfold ledger
  rw [hw.levy_step]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (hs true) (hs false)) ?_
  rw [energy,sum_mul]
  exact sum_congr rfl fun x hx => by rw [localSize,scoreAt,first_history (hw.minimal x hx)]

theorem accumulate {v : ℝ} (hv : 0 ≤ v) (hf : Schedule C e R t A F)
    (hp : Projection e) (ht : 1 ≤ t) (hw : Witness W p) (ho : Separates C e W) :
    2*v * rectangle W A A ≤ expense C e p A F + v^2 * energy p A + ledger C e p A F v := by
  refine hf.cells (Q:=fun B T => 2*v * rectangle W B B ≤
    expense C e p B T + v^2 * energy p B + ledger C e p B T v) hp ht ?_ ?_
  · intro B T _ he
    have hz : ledger C e p B T v = 0 := sum_eq_zero fun x hx => by rw [he _ hx,sum_empty,mul_zero]
    rw [hz,add_zero,expense_done p he]
    have h := base hw hp ho B
    let c := (least C e (C.outputs 0) B:ℝ)
    have hb : 0 ≤ c := Nat.cast_nonneg _
    have ha := mul_le_mul_of_nonneg_left (signed_root h (energy_nonneg p B))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hv)
    linarith only [ha,mul_nonneg (energy_nonneg p B) (sq_nonneg (Real.sqrt c - v)),
      congrArg (energy p B * ·) (Real.sq_sqrt hb)]
  intro B T w _ _ hh ih
  obtain ⟨he,hd⟩ := sides C e B w
  have hu := (congrArg (energy p) he).symm.trans (energy_join p hd)
  rw [mass_step hw C e B w,hh.expense_step p,ledger_step hh]
  linarith only [ih true,ih false,split_price hv hw hp B w,congrArg (v^2 * ·) hu]


end QGCT.Quantum.SatBand
