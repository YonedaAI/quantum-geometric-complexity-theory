module

public import QGCT.Quantum.TokenBandwidth
public import QGCT.Quantum.ArcResilience

/-!
# Geometric cost for arbitrary collections of cuts

A source wire pays once for each cut separating it from any consumer.
The amount is independent of the number of consumers across that cut.
Summing the communication bound controls the total pairwise distance
between the nonloop inputs for every finite weighted cut metric.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits QGCT.BooleanSemantics

namespace QGCT.Quantum.Placement

variable {n m : ℕ} {σ : Signature}

def crossing (C : Circuit σ n 1) (c : Wire n C.size → Bool) : Finset (Wire n C.size) :=
  (univ.filter fun p : C.Slot => c (C.slotWire p) ≠ c (.gate p.1)).image C.slotWire

private lemma orient (C : Circuit σ n 1) (c : Wire n C.size → Bool) :
    ∃ D : Finset (Fin n), ∃ K : DAGCut C D, K.bandwidth ≤ (crossing C c).card ∧
      ∀ i, i ∈ D ↔ c (.input i) ≠ c (C.outputs 0) := by
  let side := fun w => decide (c w ≠ c (C.outputs 0))
  let D := univ.filter fun i => side (.input i)
  let K : DAGCut C D := ⟨fun g => side (.gate g)⟩
  have he (w) : K.owner w = side w := by
    cases w with
    | input i => simp [DAGCut.owner,D,side]
    | gate g => rfl
  have hs (b) : K.ports b ⊆ crossing C c := by
    intro w hw
    have ho := K.owner_port hw
    rcases (mem_filter.mp hw).2.2 with ⟨rfl,rfl⟩ | ⟨g,hg,j,rfl⟩
    · simp [he,side] at ho
    refine mem_image.mpr ⟨⟨g,j⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    intro hh
    apply hg
    rw [← ho,he]
    exact congrArg (fun b => decide (b ≠ c (C.outputs 0))) hh.symm
  have hd : Disjoint (K.ports true) (K.ports false) :=
    disjoint_left.mpr fun _ h h' => (by decide : true ≠ false)
      ((K.owner_port h).symm.trans (K.owner_port h'))
  refine ⟨D,K,?_,by simp [D,side]⟩
  rw [DAGCut.bandwidth,← card_union_of_disjoint hd]
  exact card_le_card (union_subset (hs _) (hs _))

private lemma subset_card (D : Finset (Fin (m*m))) :
    ((arcInputs m).filter fun i => i ∈ D).card = (activeArcs D).card := by
  have he : (arcInputs m).filter (fun i => i ∈ D) = (activeArcs D).image finProdFinEquiv := by
    ext i
    obtain ⟨⟨p,q⟩,rfl⟩ := finProdFinEquiv.surjective i
    simp [arcInputs]
  rw [he,card_image_of_injective _ finProdFinEquiv.injective]

variable {C : Circuit σ (m*m) 1} {I : Interpretation σ Bool}

theorem cut_bound (c : Wire (m*m) C.size → Bool) (hm : 32 ≤ m)
    (hc : C.Computes I (single (directedHamiltonian m))) :
    min ((arcInputs m).filter fun i => c (.input i) = true).card
      ((arcInputs m).filter fun i => c (.input i) = false).card ≤ 31*(crossing C c).card := by
  obtain ⟨D,K,hK,hD⟩ := orient C c
  have h := (K.expansion hm hc).trans (Nat.mul_le_mul_left _ hK)
  rw [← subset_card,← subset_card] at h
  cases ho : c (C.outputs 0) <;> simpa [mem_compl,hD,ho,min_comm] using h

lemma separated {α : Type*} (T : Finset α) (f : α → Bool) :
    (∑ x ∈ T, ∑ y ∈ T, if f x ≠ f y then 1 else 0) =
      2*(T.filter fun x => f x = true).card*(T.filter fun x => f x = false).card := by
  let A := T.filter fun x => f x = true
  let B := T.filter fun x => f x = false
  have h (x) : (∑ y ∈ T, if f x ≠ f y then 1 else 0) =
      (if f x = true then B.card else 0) + (if f x = false then A.card else 0) := by
    rw [← card_filter]
    cases he : f x <;> simp [A,B]
  simp_rw [h]
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  unfold A B
  ring

theorem pair_cut (c : Wire (m*m) C.size → Bool) (hm : 32 ≤ m)
    (hc : C.Computes I (single (directedHamiltonian m))) :
    (∑ i ∈ arcInputs m, ∑ j ∈ arcInputs m, if c (.input i) ≠ c (.input j) then 1 else 0) ≤
      62*(arcInputs m).card*(crossing C c).card := by
  rw [separated _ (fun i => c (.input i))]
  let a := ((arcInputs m).filter fun i => c (.input i) = true).card
  let b := ((arcInputs m).filter fun i => c (.input i) = false).card
  have ha : a ≤ (arcInputs m).card := card_filter_le _ _
  have hb : b ≤ (arcInputs m).card := card_filter_le _ _
  have h : min a b ≤ 31*(crossing C c).card := cut_bound c hm hc
  change 2*a*b ≤ _
  rcases min_le_iff.mp h with h | h
  · linarith only [Nat.mul_le_mul h hb]
  linarith only [Nat.mul_le_mul ha h]

variable {J : Type*} [Fintype J]

def cutDistance {V : Type*} (w : J → ℕ) (c : J → V → Bool) (u v : V) : ℕ :=
  ∑ j, w j * (if c j u ≠ c j v then 1 else 0)

def cost (C : Circuit σ n 1) (w : J → ℕ) (c : J → Wire n C.size → Bool) :=
  ∑ j, w j * (crossing C (c j)).card

theorem metric (w : J → ℕ) (c : J → Wire (m*m) C.size → Bool)
    (hm : 32 ≤ m) (hc : C.Computes I (single (directedHamiltonian m))) :
    (∑ i ∈ arcInputs m, ∑ j ∈ arcInputs m, cutDistance w c (.input i) (.input j)) ≤
      62*(arcInputs m).card*cost C w c := by
  have h := sum_le_sum (s := univ) (fun r _ => Nat.mul_le_mul_left (w r) (pair_cut (c r) hm hc))
  unfold cutDistance cost
  simp_rw [mul_sum]
  simp_rw [mul_sum] at h
  rw [sum_comm] at h
  simpa only [sum_comm (s := (univ : Finset J)) (t := arcInputs m),
    mul_left_comm (w _)] using h

end QGCT.Quantum.Placement
