module

public import QGCT.Quantum.SatNeighborWire

/-!
# Coherent access to a shared circuit through its actual wires
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatNeighbor

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum
open scoped Classical BigOperators

variable {n L : ℕ} {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}
    {P Q : Finset (BitString n)}
variable {C : Circuit signature L 1} {R P₀ : Finset (Pins C)}
    {e : BitString n → BitString L}
    {A Z : Type*} [Fintype A] [Fintype Z]
    {D : Process (BitString n) A Z} {T : ℕ}
    {f : BooleanFunction n}
/-- An interface to the wires of an ordinary finite shared Boolean DAG.
All free operations may use the selected transcript, and the address
mapping may change with it and with time. -/
structure Access (D : Process (BitString n) A Z) (C : Circuit signature L 1)
    (e : BitString n → BitString L) (R : Finset (Pins C)) (T : ℕ) : Prop where
  publicControl : D.Public (record C e R) T
  wires : ∀ t < T, ∀ a, ∃ s : (↥R → Bool) → Pins C, ∀ x,
    D.oracle t x a = observe C e (s (record C e R x)) x

lemma Access.mono (h : Access D C e P₀ T) (hs : P₀ ⊆ R) : Access D C e R T := by
  let restrict := fun (i : ↥R → Bool) (u : ↥P₀) => i ⟨u.val,hs u.property⟩
  have he (x y : BitString n) (h : record C e R x = record C e R y) :
      record C e P₀ x = record C e P₀ y := congrArg restrict h
  refine ⟨⟨fun x y hxy => h.publicControl.start x y (he _ _ hxy),
    fun t ht x y hxy => h.publicControl.layer t ht x y (he _ _ hxy),
    fun x y hxy => h.publicControl.test x y (he _ _ hxy)⟩,?_⟩
  intro t ht a
  obtain ⟨s,hg⟩ := h.wires t ht a
  exact ⟨fun i => s (restrict i),hg⟩

/-- A lower bound sensitive to actual amplitudes and the full distribution
of prices. It holds simultaneously for every selection of additional
free gates and every compatible explanation of the oracle responses. -/
theorem wire_entropy (hp : Projection e) (hu : D.Public (record C e R) T)
    (hg : D.Separates T f (1/3)) {s : ℕ → A → (↥R → Bool) → Pins C}
    (hs : ∀ t < T, ∀ a x, D.oracle t x a = observe C e (s t a (record C e R x)) x) :
    (max 0 (drift f - 36 * ∑ t ∈ range T, D.price (record C e R)
      (fun j a i => debit C e R (s j a i)) t)) ^ 2 ≤
      (∑ w ∈ R, cost C e R w : ℕ) * entropy (record C e R) := by
  have hq : D.Offers (record C e R) (fun j a i => debit C e R (s j a i)) T := by
    intro t ht a
    simp only [hs t ht a]
    exact wire_offer hp (s t a)
  refine le_trans ?_ (drift_record hp R)
  apply pow_le_pow_left₀ (le_max_left _ _)
  exact max_le (by unfold drift; positivity) (Process.bounded hq hu hg)

/-- Uniform cap on residual segment costs. No fixed routing or access
pattern is required. The supplied gates have price zero. -/
theorem wire_limit (hp : Projection e) (ha : Access D C e R T)
    (hg : D.Separates T f (1/3)) {M : ℕ} (hm : ∀ w, debit C e R w ≤ M) :
    (max 0 (drift f - drift (record C e R))) ^ 2 ≤ 36 ^ 2 * T ^ 2 * (M:ℝ) := by
  have hq : D.Offers (record C e R) (fun _ _ _ => M) T := by
    intro t ht a
    obtain ⟨s,hs⟩ := ha.wires t ht a
    intro i
    obtain ⟨F,hF,hx⟩ := wire_offer hp s i
    exact ⟨F,hF.trans (hm _),fun x h => (hx x h).trans (hs x).symm⟩
  exact Process.size_lower hq ha.publicControl hg (fun _ _ _ _ => le_rfl)

lemma combine_bounds {d r a b : ℝ} (ha : r^2 ≤ a) (hb : (max 0 (d-r))^2 ≤ b)
    (hd : 0 ≤ d) :
    d^2 ≤ 2 * (a + b) := by
  have he : d ≤ r + max 0 (d-r) := sub_le_iff_le_add'.mp (le_max_right _ _)
  exact (pow_le_pow_left₀ hd he 2).trans
    (by nlinarith only [ha,hb,sq_nonneg (r - max 0 (d-r))])

theorem shared_wires (hp : Projection e) (ha : Access D C e (roots C) T)
    (hg : D.Separates T f (1/3)) :
    drift f ^ 2 ≤ 2 * (reads C e * entropy (record C e (roots C)) +
      36 ^ 2 * T ^ 2 * (max 1 (reads C e):ℕ)) :=
  combine_bounds (drift_roots hp C) (wire_limit hp ha hg (debit_bound _ _))
    (by unfold drift; positivity)

theorem counted_wires (hp : Projection e) (ha : Access D C e (roots C) T)
    (hg : D.Separates T f (1/3)) :
    drift f ^ 2 ≤ 2 * (2*C.size+1) * (((shared C).card:ℝ)+1 + 36 ^ 2 * T ^ 2) := by
  have he := (entropy_le hp (C:=C) (roots C)).trans (Nat.cast_le.mpr (roots_card _))
  have hr : (reads C e:ℝ) ≤ 2*C.size + 1 := by exact_mod_cast reads_bound C e
  have hm : ((max 1 (reads C e):ℕ):ℝ) ≤ 2*C.size + 1 := by
    push_cast
    exact max_le (by linarith) hr
  push_cast at he
  have h₁ := mul_le_mul hr he (entropy_nonneg _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 36^2*T^2 by positivity)
  refine (shared_wires hp ha hg).trans ?_
  linarith only [h₁,h₂]

end QGCT.Quantum.SatNeighbor
