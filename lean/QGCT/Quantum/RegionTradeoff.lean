module

public import QGCT.Quantum.RegionConflicts
public import QGCT.Quantum.AssignedBound

/-!
# The cost of a candidate family with many conflicts

Couple the independent exit signals to one fixed choice of triples.
An extra term in the lower bound counts candidates with three rivals.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics (directedHamiltonian)
open QGCT.Quantum.Components

namespace QGCT.Quantum.Triples

variable {n t k m : ℕ} {C : Circuit signature n 1} {U X E D A : Finset (Fin n)}
    {f : BooleanFunction n}

lemma Layout.mixed_charge (L : Layout C A) (hk : 1 ≤ k)
    (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (ht : Access.Testable f U (2*k+1) t) (hd : Disjoint D U)
    (heu : E ⊆ U) (hdu : D.card + U.card = X.card)
    (ha : ∀ i : ↥A, i.val ∈ D ∨ i.val ∈ U \ E)
    (hm : ∀ i ∈ D, 2 ≤ (readers C (.input i)).card)
    (R : Regions C U) (hr : R.Mixed E D) :
    4*k*(X.card + 2*E.card) + k*L.crowded.card ≤
      4*k*C.size + 4*X.card + 12*k*(t+2) := by
  obtain ⟨H,hs,hc₀,hex⟩ := L.crowded_count ha R hr hd hm t k
  have h := R.volume_with_raw hn hc ht hk hd hs
    (fun i hi => R.raw_cost hd (hm i hi) (hr.fresh hi t) k) hex
  obtain ⟨hup,hlo⟩ := hr.card heu hn hc ht hk
  have he : 2*k-1+1 = 2*k := by omega
  have haux : (R.active t).card ≤ 2*X.card := by have := card_le_card heu; omega
  have h₁ := card_sdiff_add_card_eq_card heu
  have h₂ := R.early_card t
  linarith only [h,haux,Nat.mul_le_mul_left k hc₀,Nat.mul_le_mul_left k hlo,
    Nat.mul_le_mul_left k h₂,congrArg (fun x => k*x) h₁,congrArg (fun x => k*x) hdu,
    congrArg (fun x => x*(R.active t).card) he,Nat.zero_le (k*H.card),
    Nat.zero_le (k*(U \ E).card)]

theorem region_tradeoff {G : Circuit signature (m*m) 1}
    (hk : 1 ≤ k) (hm : 2*k+2 ≤ m)
    (ht : ∀ U ⊆ arcInputs m, Access.Testable (directedHamiltonian m) U (2*k+1) t)
    (hn : G.NoDeadGates) (hc : G.Computes interpretation (single (directedHamiltonian m))) :
    ∃ A ⊆ arcInputs m, ∃ L : Layout G A,
      12*k*(m*m) + k*L.crowded.card ≤ (4*k+16)*G.size + 8*k*A.card + 4*(m*m) +
        12*k*(t+2) + 12*k*m := by
  classical
  let X := arcInputs m
  let P := X.filter (Ready G)
  let A := P.filter (Assignable G)
  let E := X \ P
  have hp : P ⊆ X := filter_subset _ _
  have ha : A ⊆ P := filter_subset _ _
  have he : E ⊆ X := sdiff_subset
  have hx : X.card + m = m*m := by
    unfold X
    rw [card_arcInputs, ← show m*(m-1+1) = m*m by rw [Nat.sub_add_cancel (by omega)],
      Nat.mul_add, Nat.mul_one]
  have hX : 1 < X.card := by
    rw [show X = arcInputs m from rfl,card_arcInputs]
    exact lt_of_lt_of_le (by decide : 1 < 4 * 3) (Nat.mul_le_mul (by omega) (by omega))
  have hf : Resilient (directedHamiltonian m) X 1 := hamiltonian_resilient (by omega)
  have hsum : E.card + P.card = X.card := card_sdiff_add_card_eq_card hp
  have hcnt : k*P.card ≤ k*A.card + 2*G.size := by
    have hH (i) (hi : i ∈ P \ A) : k ≤ (readers G (.input i)).card := by
      obtain ⟨hP,hA⟩ := mem_sdiff.mp hi
      by_contra! hlo
      exact hA (mem_filter.mpr ⟨hP,assignable hn hc (hamiltonian_resilient hm)
        hX hk (hp hP) (mem_filter.mp hP).2 hlo.le⟩)
    have h := (sum_le_sum hH).trans (sum_readers G (P \ A))
    rw [sum_const,smul_eq_mul] at h
    linarith only [h,congrArg (fun x => k*x) (card_sdiff_add_card_eq_card ha)]
  let L : Layout G A := ⟨fun i => Classical.choice ((mem_filter.mp i.property).2)⟩
  refine ⟨A,ha.trans hp,L,?_⟩
  suffices h : 4*k*(X.card + 2*E.card) + k*L.crowded.card ≤
      4*k*G.size + 4*X.card + 12*k*(t+2) by
    linarith only [h,hcnt,hx,congrArg (fun x => k*x) hx,
      congrArg (fun x => k*x) hsum,Nat.zero_le m]
  by_cases hs : 1 < E.card
  swap
  · have h₁ := hamiltonian_complexity (show 4 ≤ m by omega)
    rw [← card_arcInputs] at h₁
    have hb : 3*X.card ≤ 2*G.size + 2 :=
      h₁.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (complexity_le_of_computes G hc)) _)
    have hq : L.crowded.card ≤ X.card :=
      (card_le_univ _).trans ((Fintype.card_coe A).le.trans (card_le_card (ha.trans hp)))
    linarith only [Nat.mul_le_mul_left k hb,Nat.mul_le_mul_left k hq,
      Nat.mul_le_mul_left k (show E.card ≤ 1 by omega),
      Nat.zero_le (k*X.card),Nat.zero_le X.card,Nat.zero_le (k*t),Nat.zero_le k]
  let U := X.filter (Sole G)
  let D := X \ U
  have hu : U ⊆ X := filter_subset _ _
  have hf' : Resilient (directedHamiltonian m) E 1 := fun i hi => hf i (he hi)
  have hn' : ∀ i ∈ E, ¬Ready G i :=
    fun i hi h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨he hi,h⟩)
  have heu : E ⊆ U := fun i hi => mem_filter.mpr
    ⟨he hi,sole_of_not_ready hn hc hf' hs (hn' i hi)⟩
  have hus := hs.trans_le (card_le_card heu)
  have hu' : Resilient (directedHamiltonian m) U 1 := fun i hi => hf i (hu hi)
  have hd : ∀ i ∈ D, 2 ≤ (readers G (.input i)).card := by
    intro i hi
    obtain ⟨hix,hiu⟩ := mem_sdiff.mp hi
    exact multiple_of_not_sole (fun h => hiu (mem_filter.mpr ⟨hix,h⟩))
  obtain ⟨F⟩ := readers_exist hc hu' hus (fun _ hi => (mem_filter.mp hi).2)
  obtain ⟨R⟩ := chains_of_not_ready hn hc hf' hs hn'
  obtain ⟨V⟩ := Levels.make F R heu sdiff_disjoint hd hn hc hu' hus t
  obtain ⟨B,hB⟩ := V.mixed_regions hn hc hu' hus
  refine L.mixed_charge hk hn hc (ht U hu) sdiff_disjoint heu
    (card_sdiff_add_card_eq_card hu) ?_ hd B hB
  intro i
  by_cases hi : i.val ∈ U
  · exact Or.inr (mem_sdiff.mpr ⟨hi,fun h => (mem_sdiff.mp h).2 (ha i.property)⟩)
  exact Or.inl (mem_sdiff.mpr ⟨hp (ha i.property),hi⟩)

end QGCT.Quantum.Triples
