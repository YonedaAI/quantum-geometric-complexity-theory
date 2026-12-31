module

public import QGCT.Quantum.SatCorrelationStates

/-!
# A degree budget charging every input-dependent quantum operation
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatCorrelation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor
open scoped Classical BigOperators ComplexConjugate

variable {n L k m j T : ℕ} {I : Type} {θ : BitString n → I}
    {f g w : BitString n → ℂ}
variable {A Z : Type*} [Fintype A] [Fintype Z]
    {D : Process (BitString n) A Z}
def indicator (b : Bool) : ℂ := if b then 1 else 0

lemma query_step {r : BitString n → A → Bool} {V : BitString n → QuerySpace A Z}
    (hV : States θ k V) (hr : ∀ a, Degree θ m (fun x => indicator (r x a))) :
    States θ (k+m) (fun x => bitOracle Z (r x) (V x)) := by
  rintro ⟨⟨a,z⟩,b⟩
  have h (x) : bitOracle Z (r x) (V x) ((a,z),b) =
      V x ((a,z),b) + (V x ((a,z),!b) - V x ((a,z),b)) * indicator (r x a) := by
    rw [bitOracle_apply]
    cases r x a <;> simp [indicator]
  simp only [h]
  exact ((hV _).mono (Nat.le_add_right _ _)).plus (((hV _).minus (hV _)).product (hr a))

/-- Relative-degree budget of the four channels of public dependence. -/
structure Budget where
  initial : ℕ
  read : ℕ → ℕ
  layer : ℕ → ℕ
  finalTest : ℕ

def Budget.state (b : Budget) (T : ℕ) := b.initial + ∑ t ∈ range T, (b.read t + b.layer t)

def Budget.total (b : Budget) (T : ℕ) := 2 * b.state T + b.finalTest

/-- The initial amplitudes, input bits seen at each address, every
interleaved unitary matrix and the final effect can all depend on the
input, in addition to free dependence on the public transcript θ. -/
structure Covers (D : Process (BitString n) A Z) (θ : BitString n → I)
    (b : Budget) (T : ℕ) : Prop where
  initial : States θ b.initial D.start
  query : ∀ t < T, ∀ a, Degree θ (b.read t) (fun x => indicator (D.oracle t x a))
  layer : ∀ t < T, Operators θ (b.layer t) (fun x => (D.layer t x).toLinearEquiv.toLinearMap)
  finalTest : Operators θ b.finalTest D.test

variable {b : Budget}

theorem Covers.amplitudes (h : Covers D θ b T) : States θ (b.state T) (D.state T) := by
  induction T with
  | zero =>
    rw [Budget.state,sum_range_zero,add_zero]
    exact h.initial
  | succ t ih =>
    have hk : Covers D θ b t := ⟨h.initial,fun s hs => h.query s (by omega),
      fun s hs => h.layer s (by omega),h.finalTest⟩
    rw [show b.state (t+1) = b.state t + b.read t + b.layer t by
      rw [Budget.state,Budget.state,sum_range_succ];omega]
    exact (h.layer t (by omega)).apply (query_step (ih hk) (h.query t (by omega)))

theorem Covers.quadratic (h : Covers D θ b T) :
    Degree θ (b.total T) (fun x => inner ℂ (D.state T x) (D.test x (D.state T x))) :=
  h.finalTest.evaluate h.amplitudes

def raw (r : ℕ) : Budget := ⟨0,fun _ => r,fun _ => 0,0⟩

@[simp] lemma raw_total (r T : ℕ) : (raw r).total T = 2*(T*r) := by
  simp [Budget.total,Budget.state,raw]

theorem raw_covers (hp : D.Public θ T)
    (hq : ∀ t < T, ∀ a, Degree θ k (fun x => indicator (D.oracle t x a))) :
    Covers D θ (raw k) T := by
  refine ⟨states_public hp.start,hq,fun t ht => ?_,operators_public hp.test⟩
  exact operators_public (fun x y he => by rw [hp.layer t ht x y he])

end QGCT.Quantum.SatCorrelation
