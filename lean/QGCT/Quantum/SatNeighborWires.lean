module

public import QGCT.Quantum.SatNeighborInterface

/-!
# A quadratic size tradeoff on pinned SAT with coherent wire access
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
namespace Process

def pull (D : Process (BitString L) A Z) (e : BitString n → BitString L) :
    Process (BitString n) A Z where
  start x := D.start (e x)
  unit x := D.unit (e x)
  layer t x := D.layer t (e x)
  test x := D.test (e x)
  effect x := D.effect (e x)
  oracle t x := D.oracle t (e x)

@[simp] lemma accept_pull (D : Process (BitString L) A Z) (e : BitString n → BitString L)
    (T : ℕ) (x : BitString n) :
    (D.pull e).accept T x = D.accept T (e x) := by
  have h : (D.pull e).state T x = D.state T (e x) := by
    induction T with
    | zero => rfl
    | succ t ih => rw [state,state,ih];rfl
  rw [accept,h];rfl

def Decides (D : Process (BitString n) A Z) (T : ℕ) (f : BooleanFunction n) :=
  ∀ x, if f x then 2/3 ≤ D.accept T x else D.accept T x ≤ 1/3

lemma Decides.separates (h : D.Decides T f) : D.Separates T f (1/3) := by
  intro x y he
  have hx := h x
  have hy := h y
  cases h₁ : f x <;> cases h₂ : f y <;> simp [h₁,h₂] at he hx hy
  · exact le_trans (by linarith only [hx,hy]) (neg_le_abs _)
  · exact le_trans (by linarith only [hx,hy]) (le_abs_self _)

end Process

variable {B : Process (BitString L) A Z}

lemma Access.pull (h : Access B C id R T) (e : BitString n → BitString L) :
    Access (B.pull e) C e R T := by
  refine ⟨⟨fun x y hxy => h.publicControl.start (e x) (e y) hxy,
    fun t ht x y hxy => h.publicControl.layer t ht (e x) (e y) hxy,
    fun x y hxy => h.publicControl.test (e x) (e y) hxy⟩,?_⟩
  intro t ht a
  obtain ⟨s,hs⟩ := h.wires t ht a
  exact ⟨s,fun x => hs (e x)⟩

/-- The input already has SAT table length L. Every gate with at least two
consumers and the circuit output are free classical controls. Each query
can read an arbitrary wire coherently. The bound holds for arbitrary
shared preprocessing, arbitrary workspace and arbitrary public routing. -/
theorem sat_wires (hl : 6740 ≤ L) (ha : Access B C id (roots C) T)
    (hg : B.Decides T (Table L)) :
    L ^ 2 ≤ 13000^2 * (2 * (2*C.size+1) * ((shared C).card+1 + 36 ^ 2 * T ^ 2)) := by
  obtain ⟨n,hn,e,hp,he⟩ := dense_projection hl
  have hh : (B.pull e).Decides T (parity n) := by
    intro x
    rw [Process.accept_pull,← he]
    exact hg (e x)
  have hu := counted_wires hp (ha.pull e) hh.separates
  have hv : (n:ℝ) ≤ drift (parity n) := parity_sensitivity n
  have hw : n^2 ≤ 2 * (2*C.size+1) * ((shared C).card+1 + 36 ^ 2 * T ^ 2) := by
    exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg _) hv 2).trans hu
  have hc := Nat.pow_le_pow_left hn 2
  rw [mul_pow] at hc
  exact hc.trans (Nat.mul_le_mul_left _ hw)

/-- If the total number of free reused gates plus the squared query count
is bounded independently of length, the required preprocessor size is
quadratic. The same inequality applies to growing resource budgets. -/
theorem sat_resource (hl : 6740 ≤ L) (ha : Access B C id (roots C) T)
    (hg : B.Decides T (Table L)) {k : ℕ} (hk : (shared C).card + T^2 ≤ k) :
    L ^ 2 ≤ 13000^2 * (2 * (2*C.size+1) * (36^2*k+1)) := by
  exact (sat_wires hl ha hg).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))

end QGCT.Quantum.SatNeighbor
