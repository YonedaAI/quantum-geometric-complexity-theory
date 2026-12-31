module

public import QGCT.Masking.QueryBitThreshold

/-!
# One bit from one Euler coefficient

Apply a single inequality to the degree-d local denominator coefficient.
Activity of the return power is necessary and sufficient. No root of a
complex number or knowledge of the remaining coefficients is needed.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands QGCT.Langlands.Arithmetic
open Filter PowerSeries FiniteField Asymptotics
open scoped Classical PowerSeries.WithPiTopology

namespace Coherent.Binary

open Amplifier

variable {F : Type*} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {e : ℕ} [NeZero e] {H : Subgroup (Gal(Extension F p e / F))}
    [Fintype (Gal(Extension F p e / F) ⧸ H)] [DecidableEq (Gal(Extension F p e / F) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H) (P : Place F)

def globalBit : Meter := fun _ m _ t D g =>
  if -2*(coeff 1 (∏' Q : Place F, (probeFactor h s (D.evenFlag g t) Q)⁻¹)).re <
    (Nat.card F:ℝ)*m^(2*t) then 0 else 1

def placeBit : Meter := fun _ m _ t D g =>
  if (2:ℝ)^Nat.gcd H.index (degree P) *
    ‖coeff (degree P) (probeFactor h s (D.evenFlag g t) P)‖ <
    ((m:ℝ)^(2*t))^Nat.gcd H.index (degree P) then 0 else 1

theorem global_readout : Readout (globalBit h s) 1 := by
  refine ⟨zero_le_one,fun _ _ _ => 0,?_⟩
  intro n m B t D g
  simp only [globalBit,← D.below_euler h s g,zero_add]

theorem place_readout (hp : Odd (degree P / Nat.gcd H.index (degree P))) :
    Readout (placeBit h s P) 1 := by
  refine ⟨zero_le_one,fun _ _ _ => 0,?_⟩
  intro n m B t D g
  simp only [placeBit,← D.below_place h s g P hp,zero_add]

theorem place_zero (hp : Even (degree P / Nat.gcd H.index (degree P))) :
    Readout (placeBit h s P) 0 := by
  let empty (n m : ℕ) : Probe n m := ⟨fun _ => origin n,fun _ => false⟩
  refine ⟨le_rfl,fun n m t => placeBit h s P n m 0 t (empty n m) (fun _ => false),?_⟩
  intro n m B t D g
  rw [add_zero,ite_self]
  unfold placeBit
  rw [D.local_blind h s g P hp (empty n m) (fun _ => false)]

theorem place_criterion (T : ℕ → ℕ) {ε : ℕ → ℝ} (he : ∀ᶠ n in atTop, 0 ≤ ε n) :
    PreservesBoth (placeBit h s P) T ε ↔
      Odd (degree P / Nat.gcd H.index (degree P)) ∧
      (fun n : ℕ => (n:ℝ) / Real.log n) =O[atTop] (fun n => (T n:ℝ)) ∧
      ∀ᶠ n in atTop, ε n < 1 := by
  rcases Nat.even_or_odd (degree P / Nat.gcd H.index (degree P)) with hp|hp
  · rw [(place_zero h s P hp).criterion T he]
    constructor
    · rintro ⟨_,hh⟩
      obtain ⟨n,hn,hl⟩ := (he.and hh).exists
      exact False.elim (hl.not_ge hn)
    exact fun hh => False.elim (Nat.not_even_iff_odd.mpr hh.1 hp)
  rw [(place_readout h s P hp).criterion T he]
  simp only [hp,true_and]

end Coherent.Binary

end QGCT.Masking
