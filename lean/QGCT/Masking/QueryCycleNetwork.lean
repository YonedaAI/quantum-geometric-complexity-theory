module

public import QGCT.Masking.QueryCycleObstruction

/-!
# Local arithmetic coefficients detect asymptotic resource obstruction

At a fixed closed place the contextual network comparisons of the
raw Gram matrices characterize superpolynomial size or price exactly
when the return exponent is odd. Even return makes all comparisons
trivial at every positive width.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Complexity Cslib.Encoding FiniteField QGCT.Moments QGCT.Langlands
open QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.Cycles

open Witness PlaceGram

variable {n q : ℕ} {F : Finset (BooleanFunction n)} {x : BooleanFunction n}
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H) (R : Place K)
    {X : Type*} [PseudoMetricSpace X] {a b : X}

theorem exposes (ho : Odd (degree R / Nat.gcd H.index (degree R))) (hab : 0 < dist a b) :
    Exposed a b (raw h s R (@translates n) q) F x ↔
      Gains F (Nat.gcd H.index (degree R)) q x := by
  have he : raw h s R (@translates n) q = power n (Nat.gcd H.index (degree R)) q := by
    rw [ordinary]
    funext f U
    rw [Recovery.localData_eq _ _ ho,power]
  rw [he,exposed_iff hab,Gains]

theorem criterion (hab : 0 < dist a b)
    (T : (n : ℕ) → ℕ → Finset (BooleanFunction n)) (o : ℕ → ℕ → ℕ → ℕ) (y : Tables)
    (ht : ∀ n, 0 < n → ∀ u, (T n u).Nonempty) :
    let c := Nat.gcd H.index (degree R)
    Obstructs (fun n u => Exposed a b (raw h s R (@translates n) (o n c u)) (T n u) (y n)) ↔
      Odd (degree R / c) ∧ Obstructs (fun n u => Gains (T n u) c (o n c u) (y n)) := by
  dsimp only
  rcases Nat.even_or_odd (degree R / Nat.gcd H.index (degree R)) with he|ho
  · rw [iff_false_intro (Nat.not_odd_iff_even.mpr he),false_and,iff_false]
    intro hf
    obtain ⟨n,hn,hx⟩ := hf 0 1
    rw [exposed_iff hab,(even_collapse h s R _ he (ht n hn _) _).rank,
      (even_collapse h s R _ he (insert_nonempty ..) _).rank] at hx
    exact (lt_irrefl _ hx)
  simp only [Obstructs,exposes h s R ho hab,ho,true_and]

theorem network_gate (hab : 0 < dist a b) (L : Language Bool) :
    let c := Nat.gcd H.index (degree R)
    Obstructs (fun n u => Exposed a b (raw h s R (@translates n) (gateOrder n c u))
      (Table.circuits n u) (L.slice n)) ↔
      Odd (degree R / c) ∧ L ∉ Circuits.Boolean.PPolyOn encBits := by
  exact (criterion h s R hab _ _ L.slice
    (fun _ hn _ => (Table.nonempty_classes (.inl hn)).1)).trans
    (and_congr_right fun _ => language (Nat.gcd_pos_of_pos_right _ (degree_pos R)) L)

theorem network_price (hab : 0 < dist a b) (y : Tables) :
    let c := Nat.gcd H.index (degree R)
    Obstructs (fun n u => Exposed a b (raw h s R (@translates n) (priceOrder n c u))
      (Table.prices n u) (y n)) ↔
      Odd (degree R / c) ∧ ¬ PolynomiallyBounded (fun n => batchSize (y n)) := by
  exact (criterion h s R hab _ _ y
    (fun _ hn _ => (Table.nonempty_classes (.inl hn)).2)).trans
    (and_congr_right fun _ => batch (Nat.gcd_pos_of_pos_right _ (degree_pos R)) y)

end Coherent.Cycles

end QGCT.Masking
