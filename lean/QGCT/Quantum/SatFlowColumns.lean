module

public import QGCT.Quantum.SatFlowLocal

/-!
# Uniform bounds on subcubes and full columns
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open QGCT.Quantum.Unbranched

variable {R P : Finset (Pins C)} {v w : Pins C}

variable {d : BitString (Span b) → BitString L} {f : Dictionary b}
    {u v' : BitString (Count b)}

def column (j : Fin b) : Fin (Rows b) ↪ Fin (Count b) :=
  ⟨fun i => finProdFinEquiv (i,j),fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩

lemma light_column (hb : 0 < b) (C : Circuit signature L 1)
    (e : BitString (Count b) → BitString L) :
    ∃ j : Fin b, b * ∑ i, price C e (column j i) ≤ 2*C.size+1 := by
  let w (j : Fin b) := ∑ i, price C e (column j i)
  obtain ⟨j,_,hj⟩ := exists_min_image univ w ⟨⟨0,hb⟩,mem_univ _⟩
  have hs := sum_le_sum hj
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
  refine ⟨j,hs.trans ?_⟩
  change (∑ v : Fin b, ∑ i : Fin (Rows b), price C e (finProdFinEquiv (i,v))) ≤ _
  rw [sum_comm,← Fintype.sum_prod_type',Equiv.sum_comp finProdFinEquiv]
  exact (price_total C _).trans (reads_bound C _)

lemma Alternates.parity (n : ℕ) : Alternates (Cslib.parity n) := by
  intro x i
  rw [parity_update_not]
  simp

lemma Specializes.parity (hs : Specializes b d) (hc : ComputesSAT C) :
    SatFlow.response C (bind d (Cslib.parity b)) = Cslib.parity (Count b) := by
  rw [hs.response hc]
  funext x
  exact row_parity x

theorem column_lower (hb : 0 < b) (hp : Projection d) (hs : Specializes b d)
    (hc : ComputesSAT C) :
    ∃ j : Fin b, ∀ x,
      (b:ℝ)*(Rows b:ℝ)^2 ≤ 4 * (2*(C.size:ℝ)+1) *
        localEntropy C (bind d (parity b)) (column j) x := by
  let e := bind d (parity b)
  have hf : Alternates (response C e) := (hs.parity hc).symm ▸ Alternates.parity _
  obtain ⟨j,hj⟩ := light_column hb C e
  refine ⟨j,fun x => ?_⟩
  have ht : (b:ℝ) * ((∑ i, price C e (column j i) : ℕ):ℝ) ≤ 2*(C.size:ℝ)+1 := by
    exact_mod_cast hj
  refine (mul_le_mul_of_nonneg_left (local_lower (hp.bind _) hf (column j) x)
      (by positivity : 0 ≤ (b:ℝ))).trans ?_
  rw [← mul_assoc,mul_left_comm (b:ℝ) 4]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num))
    (local_nonneg _ _ _ _)

theorem sat_local (hl : 6740 ≤ L) :
    ∃ n, L ≤ 13000*n ∧ ∃ e : BitString n → BitString L, Projection e ∧
      ∀ a : ℕ, ∀ C : Circuit signature L 1, ComputesSAT C → C.size ≤ a*L →
      ∃ S : Finset (Fin n), n ≤ 2*S.card ∧
        ∀ k, ∀ π : Fin k ↪ Fin n, (∀ i, π i ∈ S) → ∀ x,
          (k:ℝ) ≤ 8 * (2*a+1) * 13000 * localEntropy C e π x := by
  obtain ⟨n,hn,e,hp,he⟩ := dense_projection hl
  refine ⟨n,hn,e,hp,?_⟩
  intro a C hc hg
  let t := 2*(2*a+1)*13000
  have ht : 2*(2*C.size+1) ≤ n*t := by
    have hu := hg.trans (Nat.mul_le_mul_left a hn)
    calc
      _ ≤ 2*(2*(a*(13000*n))+n) := by omega
      _ ≤ _ := by unfold t;nlinarith
  refine ⟨_,cheap_many C e t ht,?_⟩
  intro k π hπ x
  have hf : Alternates (response C e) := by rw [hc.response_eq he];exact Alternates.parity n
  exact (every_restriction hp hf hπ x).trans_eq (by unfold t;push_cast;ring)

end QGCT.Quantum.SatFlow
