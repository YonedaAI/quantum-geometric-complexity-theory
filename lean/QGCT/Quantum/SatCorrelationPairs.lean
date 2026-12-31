module

public import QGCT.Quantum.SatCorrelationCells

/-!
# Answer-reversing symmetries force degree and query cost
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
/-- A symmetry fixing the public data and the observed bits while swapping
the two answers. The permutation may depend on the set of observations. -/
structure Reverses (θ : BitString n → I) (h : BooleanFunction n)
    (μ : BitString n → ℝ) (S : Finset (Fin n)) (π : Equiv.Perm (BitString n)) : Prop where
  publicData : ∀ x, θ (π x) = θ x
  fixed : ∀ x, ∀ i ∈ S, π x i = x i
  flips : ∀ x, h (π x) = !(h x)
  weights : ∀ x, μ (π x) = μ x

def Hidden (θ : BitString n → I) (h : BooleanFunction n) (μ : BitString n → ℝ) (k : ℕ) :=
  ∀ S : Finset (Fin n), S.card < k → ∃ π, Reverses θ h μ S π

variable {h : BooleanFunction n} {μ : BitString n → ℝ} {b : Budget}

theorem Hidden.cancels (hu : Hidden θ h μ k) (hj : j < k) :
    Cancels θ j (signed h μ) := by
  intro g hg
  obtain ⟨S,hS,hg⟩ := hg
  obtain ⟨π,hπ⟩ := hu S (lt_of_le_of_lt hS hj)
  have he : ∑ x, signed h μ x * g x = - ∑ x, signed h μ x * g x := by
    refine Eq.trans (Equiv.sum_comp π (fun x => signed h μ x * g x)).symm ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [hg _ _ (hπ.publicData x) (hπ.fixed x),signed,hπ.flips,hπ.weights]
    cases h x <;> simp
  have hz := sub_eq_zero.mpr he
  rw [sub_neg_eq_add,← two_mul,mul_eq_zero] at hz
  exact hz.resolve_left (by norm_num)

theorem Covers.blind (hb : Covers D θ b T) (hu : Hidden θ h μ k)
    (hk : b.total T < k) : ∑ x, μ x * advantage D T h x = 0 :=
  hb.zero (hu.cancels hk)

theorem Covers.required (hb : Covers D θ b T)
    (hu : Hidden θ h (fun _ => 1) k) (hg : D.Decides T h) : k ≤ b.total T := by
  by_contra! he
  exact hb.decides hg (hu.cancels he)

theorem public_required (hp : D.Public θ T)
    (hq : ∀ t < T, ∀ a, Degree θ j (fun x => indicator (D.oracle t x a)))
    (hu : Hidden θ h (fun _ => 1) k) (hg : D.Decides T h) : k ≤ 2*(T*j) := by
  simpa only [raw_total] using (raw_covers hp hq).required hu hg

/-- No assumption on circuit complexity or entropy of θ occurs here. -/
theorem projection_required {e : BitString n → BitString L}
    {D : Process (BitString n) (Fin L) Z} (he : Projection e) (hp : D.Public θ T)
    (hq : ∀ t < T, D.oracle t = e)
    (hu : Hidden θ h (fun _ => 1) k) (hg : D.Decides T h) : k ≤ 2*T := by
  rw [← Nat.mul_one T]
  refine public_required (T:=T) hp ?_ hu hg
  intro t ht i
  simp only [hq t ht]
  rcases he i with ⟨c,hc⟩|⟨j,hj⟩
  · exact Degree.public_value (fun x y _ => by rw [hc,hc])
  exact Local.degree ⟨{j},by simp,fun x y _ h => by simp [hj,h j (mem_singleton_self _)]⟩

end QGCT.Quantum.SatCorrelation
