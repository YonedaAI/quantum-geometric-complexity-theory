module

public import QGCT.Quantum.SatCorrelationCoupling

/-!
# Equality of all low-degree coherent measurement averages
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatCorrelation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {r : ℕ}

namespace Layout

variable (π : Layout n k r)
def indicatorOf (b : Bool) (c : Record k r) (x : BitString n) : ℂ :=
  if π.view b x = c then 1 else 0

lemma balanced {d : ℕ} (hd : d < 2*k) (c : Record k r) :
    Cancels (fun _ => ()) d (fun x => π.indicatorOf true c x - π.indicatorOf false c x) := by
  intro g hg
  obtain ⟨S,hS,hg⟩ := hg
  obtain ⟨σ,he,hx⟩ := π.couple (lt_of_le_of_lt hS hd)
  simp only [sub_mul,sum_sub_distrib]
  apply sub_eq_zero.mpr
  refine Eq.trans (Equiv.sum_comp σ (fun x => π.indicatorOf true c x * g x)).symm ?_
  refine sum_congr rfl fun x _ => ?_
  simp only [indicatorOf,he,hg (σ x) x rfl (hx x)]

lemma split_record (b : Bool) (f : Record k r → BitString n → ℂ) :
    (∑ x, f (π.view b x) x) = ∑ c, ∑ x, π.indicatorOf b c x * f c x := by
  rw [sum_comm (t:=(univ : Finset (BitString n)))]
  exact sum_congr rfl fun x _ => by simp [indicatorOf]

/-- Arbitrary complex observables of low relative degree cannot distinguish
the two records on a uniform input. They may depend freely on the entire
observed record. -/
theorem indistinguishable {d : ℕ} (hd : d < 2*k) {f : Record k r → BitString n → ℂ}
    (hf : ∀ c, Degree (fun _ => ()) d (f c)) :
    (∑ x, f (π.view true x) x) = ∑ x, f (π.view false x) x := by
  rw [split_record,split_record]
  refine sum_congr rfl fun c _ => ?_
  have h := hf c _ (π.balanced hd c)
  simp only [sub_mul,sum_sub_distrib] at h
  exact sub_eq_zero.mp h

variable {A Z : Type*} [Fintype A] [Fintype Z]

/-- Includes arbitrary advice, unitaries and effects whose entries
are within the public degree budget. Even the whole choice of process
is free after the record is known. -/
theorem quantum_laws {D : Record k r → Process (BitString n) A Z}
    {b : Budget} (hb : ∀ c, Covers (D c) (fun _ => ()) b T) (hd : b.total T < 2*k) :
    (∑ x, (D (π.view true x)).accept T x) = ∑ x, (D (π.view false x)).accept T x := by
  have h := π.indistinguishable hd (f:=fun c x =>
    inner ℂ ((D c).state T x) ((D c).test x ((D c).state T x))) (fun c => (hb c).quadratic)
  simpa only [Complex.re_sum,Process.accept,prob] using congrArg Complex.re h

omit [Fintype A] in
theorem coherent_laws (hp : Projection e) (B : Record k r → BitAlgorithm L Z)
    (ht : T < k) :
    (∑ x, (B (π.view true x)).accept T (e x)) =
      ∑ x, (B (π.view false x)).accept T (e x) := by
  let D := fun c => Process.controlled e (fun _ => ()) (fun _ => B c)
  have hk (c) : Covers (D c) (fun _ => ()) (raw 1) T := by
    apply raw_covers (controlled_public _ _)
    intro t _ i
    change Degree (fun _ => ()) 1 (fun x => indicator (e x i))
    rcases hp i with ⟨d,he⟩|⟨j,hj⟩
    · exact Degree.public_value (fun x y _ => by rw [he,he])
    exact Local.degree ⟨{j},by simp,fun x y _ h => by simp [hj,h j (mem_singleton_self _)]⟩
  have h := π.quantum_laws hk (by rw [raw_total];omega)
  simpa only [D,Process.controlled_accept] using h

end Layout

end QGCT.Quantum.SatCorrelation
