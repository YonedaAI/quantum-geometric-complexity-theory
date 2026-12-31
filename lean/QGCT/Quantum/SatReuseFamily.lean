module

public import QGCT.Quantum.SatReuseStates
public import QGCT.Quantum.SatReuseRename

/-!
# Jointly independent truth values and disjoint adversary tests
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatReuse

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n k m : ℕ} {C : Circuit signature n 1}

variable {L : ℕ} {D : Circuit signature L 1}
    {e : BitString (k+1) → BitString L}

def released (D : Circuit signature L 1) (e : BitString (k+1) → BitString L)
    (g : Fin m ↪ Fin D.size) (x : BitString (k+1)) : BitString m :=
  fun i => observe D e (.gate (g i)) x

/-- A family of tests with independent Boolean outputs and disjoint
input support, all realized on actual shared gates of the same DAG. -/
structure Family (D : Circuit signature L 1) (e : BitString (k+1) → BitString L)
    (m : ℕ) where
  gates : Fin m ↪ Fin D.size
  shared : ∀ i, gates i ∈ SatFlow.shared D
  labels : BitString (k+1) → BitString m
  law : ∀ (a b : BitString m) (c : Bool),
    (univ.filter fun x => released D e gates x = a ∧ labels x = b ∧ response D e x = c).card =
      2^(k-2*m)
  W : Fin m → BitString (k+1) → BitString (k+1) → ℝ
  simultaneous : Capacity (fun x y => ∑ i, W i x y)
  separate : ∀ i j, Residual (W i) labels (observe D e (.gate (gates j)))
  disjoint : ∀ i j, i ≠ j → ∀ x y z, W i x y * W j x z = 0
  p : Fin m → BitString (k+1) → ℝ
  unit : ∀ i, energy (p i) univ = 1
  apart : ∀ i j, i ≠ j → ∀ x, p i x * p j x = 0
  value : ∀ i, quotient (W i) (p i) = m

lemma Family.distinct (F : Family D e m) :
    Function.Injective (fun i => observe D e (.gate (F.gates i))) := by
  intro i j he
  have hl := F.law (fun u => decide (u = i)) 0 false
  obtain ⟨x,hx⟩ := card_pos.mp ((show 0 < 2^(k-2*m) by positivity).trans_eq hl.symm)
  have hx' := (mem_filter.mp hx).2.1
  have hu : released D e F.gates x i = released D e F.gates x j := congrFun he x
  simpa [hx',eq_comm] using hu

theorem Family.first (F : Family D e m) (i j : Fin m) :
    SatConditional.keep (F.W i) (observe D e (.gate (F.gates j))) = fun _ _ => 0 := by
  funext x y
  unfold SatConditional.keep
  split
  · rename_i he
    exact by_contra fun hn => (F.separate i j).opposite x y hn he
  rfl

theorem Family.cubic (F : Family D e m) :
    (∑ i, quotient (F.W i) (F.p i) ^ 2) = (m:ℝ)^3 := by
  simp only [F.value,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

variable (h : 3*m ≤ k)

include h in
theorem mapped_family {a : Fin (k+1) → Fin L} (ha : ∀ x, e x ∘ a = x) :
    Nonempty (Family ((chain k).mapInputs a) e m) := by
  obtain ⟨g,hg,he⟩ := choose_shared h
  have hx (i : Fin m) : observe ((chain k).mapInputs a) e (.gate (g i)) =
      fun x => checks h x i := (mapped_observe ha _ _).trans (funext (he i))
  have hr : released ((chain k).mapInputs a) e g = checks h :=
    funext fun x => funext fun i => congrFun (hx i) x
  refine ⟨⟨g,fun i => Twice.shared ((hg i).mapped a),tag h,?_,
    fun i => channel h (oneHot m i),aggregate h _,?_,?_,
    fun i => state h (oneHot m i),fun i => state_unit h _,?_,fun i => state_channel h _⟩⟩
  · intro b c d
    rw [hr,mapped_chain ha]
    exact independent h _ _ _
  · intro i j
    rw [hx]
    exact channel_residual h _ _
  · exact fun i j hij => channel_disjoint h (mt (fun he => (oneHot m).injective he) hij)
  exact fun i j hij => state_disjoint h (mt (fun he => (oneHot m).injective he) hij)


end QGCT.Quantum.SatReuse
