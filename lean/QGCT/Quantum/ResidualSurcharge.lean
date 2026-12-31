module

public import QGCT.Quantum.ResidualReceipt

/-!
# An extra unit for each unique reader after earlier local restrictions

Costs on the right refer to the original circuit and the live
binary budget separately. The promise and the entire reserve of
late coordinates together lose at most one extra m² term before
division by k. No bound on reuse of a guard bit is required.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon

namespace Frame

variable {m k t K P d : ℕ} {C : Circuit signature (m*m) 1}
    (D : Frame C (arcInputs m) (fun _ => True))
    {i j : Fin (m*m)} {L S T : Finset (Fin (m*m))} {g : Fin C.size}
    {B : Finset (Fin m)} {x y : BitString (m*m)}

open scoped Classical

def space (d t : ℕ) := Residual.size (6*d+6) t

def reserveSize (d t m : ℕ) := count (space d t) t*m + 1

def surplus (d t : ℕ) := count (space d t) t + 8*t + 1

lemma panel_size (hB : B.card ≤ t) (hm : d+2*t+12 ≤ m) :
    d+8*m+1 < (eligible B).card := by
  have h₁ := eligible_size B
  have h₂ := Nat.mul_le_mul_right m (show d+2*B.card+11 ≤ m-1 by omega)
  have h₃ := Nat.mul_le_mul_left d (show 1 ≤ m by omega)
  linarith only [h₁,h₂,h₃,show 2 ≤ m by omega]

lemma reserveSize_cost (hm : k*surplus d t ≤ m) (h : 1 ≤ m) :
    k*(reserveSize d t m + 8*t*m) ≤ m*m := by
  have h₁ := Nat.mul_le_mul_right m hm
  have h₂ := Nat.mul_le_mul_left k h
  unfold reserveSize
  unfold surplus at h₁
  linarith only [h₁,h₂]

def feeSize (k P : ℕ) := 2*(k*P)

def initialBound (k K P : ℕ) :=
  let t := feeSize k P
  let p := invoice k P t
  let d := depth K p k
  12*d+30+2*t+2*(k*P+1)+margin K p k+space d t+k*surplus d t

theorem surcharge (hb : D.Bound P) (hK : D.bounded K) (hcl : D.clean)
    (hk : 0 < k) (het : 2 ≤ K) (hm : initialBound k K P ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    3*k*D.active.card + k*(D.solo k).card ≤
      k*D.binary.card + (229+28*K)*C.size + 197*(m*m) := by
  let t := feeSize k P
  let p := invoice k P t
  let d := depth K p k
  change 12*d+30+2*t+2*(k*P+1)+margin K p k+space d t+k*surplus d t ≤ m at hm
  have hcost := reserveSize_cost (show k*surplus d t ≤ m by omega) (by omega)
  have hinj := D.marked_distinct hc hb (hamiltonian_resilient (by omega)) (k:=k)
  have hsize : ∀ B : Finset (Fin m), B.card ≤ t → d+8*m+1 < (eligible B).card :=
    fun _ h => panel_size h (by omega)
  have hs : D.solo k ⊆ arcInputs m := (D.solo_sub k).trans D.sub
  by_cases hsmall : (D.solo k).card ≤ reserveSize d t m
  · have hp : D.Bound p := fun g => (hb g).trans (Nat.le_add_right _ _)
    have hE : d+8*m+1 < (arcInputs m).card :=
      (hsize ∅ (by simp)).trans_le (card_le_card (eligible_sub ∅))
    have ht : Panel (fun _ => True) (directedHamiltonian m) (arcInputs m) d := by
      apply Panel.total
      refine ⟨le_rfl,?_⟩
      intro i hi j hj l hl hij ho R _ _ _ hR z
      exact Shield.test hi hj hl hij ho _ z (by have := vertices_card R; omega)
    have h := D.charge hK hp hk (by omega) hc ht hE (by omega)
    have h' := Nat.mul_le_mul_left k (hsmall.trans (Nat.le_add_right _ (8*t*m)))
    linarith only [h,h',hcost]
  have hi : Set.InjOn (fun i => (D.marker i).val) ↑(D.solo k) :=
    fun _ hi _ hj h => hinj hi hj (Fin.ext h)
  obtain ⟨W,hW,hw,hl⟩ := ordered_cut (D.solo k) _ hi
    ((D.solo k).card - reserveSize d t m) (Nat.sub_le _ _)
  let L := D.solo k \ W
  have hL : L ⊆ D.solo k := sdiff_subset
  have hl' : L.card + W.card = (D.solo k).card := card_sdiff_add_card_eq_card hW
  have hres : L.card = reserveSize d t m := by omega
  have hm' (i) (h : i ∈ L) : (vertices (D.locks i)).card ≤ t :=
    (vertices_card _).trans (Nat.mul_le_mul_left 2 (D.lock_cost hb (D.solo_cap (hL h))))
  obtain ⟨B,hB,ho⟩ := supply (hL.trans hs) hm'
    (show count (space d t) t*m < L.card by rw [hres]; exact Nat.lt_succ_self _)
  have hp : Panel (Enabled B L D.locks D.z) (directedHamiltonian m) (eligible B) d :=
    rich _ (by omega) hB ho hm' (show space d t ≤ m by omega) (fun _ _ => D.locks_sub hcl _)
      (fun _ h => (D.position hcl (hL h)).2)
  have hT : W ∩ eligible B ⊆ D.solo k := inter_subset_left.trans hW
  obtain ⟨F,hf,hk',ha,hf'⟩ := D.issue (by omega) hb hK het hB hc hT inter_subset_right
    (hinj.mono hT) hL (fun i h j hj => hl i (mem_inter.mp h).1 j hj)
  have hg := F.charge hk' hf hk (by omega) hc hp (hsize _ hB) (show margin K p k ≤ m by omega)
  have hx : W.card ≤ (W ∩ eligible B).card+2*t*m :=
    (loss (hW.trans hs) B).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 hB)) _)
  have hsum : 3*D.active.card+(D.solo k).card+F.binary.card ≤
      3*F.active.card+D.binary.card+(reserveSize d t m + 8*t*m) := by
    rw [show 8*t*m = 4*(2*t*m) by ring]
    omega
  linarith only [hg,hcost,Nat.mul_le_mul_left k hsum]

end Frame

end QGCT.Quantum.Residual
