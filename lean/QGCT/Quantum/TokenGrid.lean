module

public import QGCT.Quantum.TokenLine
public import Cslib.Computability.Circuit.Boolean.Basic

/-!
# Lattice layouts of Hamiltonicity circuits

Only the active input sites have bounded density. The gates can be
placed arbitrarily and even share a site. The cost adds the coordinate
spans of each source and all its readers, with no multiplicity charge
for a broadcast. A radius bound on each argument gives a size tradeoff.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits QGCT.BooleanSemantics

namespace QGCT.Quantum.Placement

variable {n m d : ℕ} {σ : Signature}

def taxicab (x y : Fin d → ℕ) := ∑ i, Nat.dist (x i) (y i)

def wireLength (C : Circuit σ n 1) (z : Wire n C.size → Fin d → ℕ) :=
  ∑ i, lineCost C (fun w => z w i)

def edgeLength (C : Circuit σ n 1) (z : Wire n C.size → Fin d → ℕ) :=
  ∑ p : C.Slot, taxicab (z (C.slotWire p)) (z (.gate p.1))

theorem wire_le_edges (C : Circuit σ n 1) (z : Wire n C.size → Fin d → ℕ) :
    wireLength C z ≤ edgeLength C z := by
  unfold wireLength edgeLength taxicab
  rw [sum_comm (γ := C.Slot)]
  exact sum_le_sum (fun i _ => line_le_arguments C (fun w => z w i))

section Packing

variable {α : Type*} (S : Finset α) (p : α → Fin d → ℕ)
    {T : Type*} [Fintype T] (tag : α → T)
    (hp : Set.InjOn (fun u => (p u,tag u)) ↑S)
include hp

lemma ball (x : Fin d → ℕ) (r : ℕ) :
    (S.filter fun u => taxicab (p u) x ≤ r).card ≤ Fintype.card T * (2*r+1)^d := by
  let B := S.filter fun u => taxicab (p u) x ≤ r
  have hb (u : ↥B) (i : Fin d) : Nat.dist (p u i) (x i) ≤ r :=
    (single_le_sum (f := fun i => Nat.dist (p u i) (x i))
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (mem_filter.mp u.property).2
  let shift : ↥B → T × (Fin d → Fin (2*r+1)) := fun u =>
    (tag u, fun i => ⟨p u i + r - x i, by have h := hb u i; unfold Nat.dist at h; omega⟩)
  have hinj : Function.Injective shift := by
    intro u v h
    apply Subtype.ext
    apply hp (mem_filter.mp u.property).1 (mem_filter.mp v.property).1
    refine Prod.ext ?_ (congrArg Prod.fst h)
    funext i
    have he := congrArg Fin.val (congrFun (congrArg Prod.snd h) i)
    change p u i + r - x i = p v i + r - x i at he
    change p u i = p v i
    have hu := hb u i
    have hv := hb v i
    unfold Nat.dist at hu hv
    omega
  simpa [B,Fintype.card_fun] using Fintype.card_le_of_injective shift hinj

theorem dispersion {r : ℕ} (hr : 2 * (Fintype.card T * (2*r+1)^d) ≤ S.card) :
    S.card * (S.card * (r+1)) ≤ 2*(∑ u ∈ S, ∑ v ∈ S, taxicab (p u) (p v)) := by
  classical
  rw [sum_comm,mul_sum,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro v _
  let B := S.filter fun u => taxicab (p u) (p v) ≤ r
  have hB : 2*B.card ≤ S.card :=
    (Nat.mul_le_mul_left 2 (ball S p tag hp (p v) r)).trans hr
  have hc := card_sdiff_add_card_eq_card (show B ⊆ S from filter_subset _ _)
  have hd : (∑ _ ∈ S \ B, (r+1)) ≤ ∑ u ∈ S, taxicab (p u) (p v) := by
    refine le_trans ?_ (sum_le_sum_of_subset (show S \ B ⊆ S from sdiff_subset))
    apply sum_le_sum
    intro u hu
    exact Nat.lt_of_not_ge fun h => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,h⟩)
  rw [sum_const,smul_eq_mul] at hd
  have h := Nat.mul_le_mul_right (r+1) (show S.card ≤ 2*(S \ B).card by omega)
  rw [mul_assoc] at h
  exact h.trans (Nat.mul_le_mul_left 2 hd)

end Packing

variable {C : Circuit σ (m*m) 1} {I : Interpretation σ Bool}
    (z : Wire (m*m) C.size → Fin d → ℕ) (hm : 32 ≤ m)
    (hc : C.Computes I (single (directedHamiltonian m)))

include hm hc

theorem grid_metric :
    (∑ i ∈ arcInputs m, ∑ j ∈ arcInputs m, taxicab (z (.input i)) (z (.input j))) ≤
      62*(arcInputs m).card*wireLength C z := by
  have h := sum_le_sum (s := univ) (fun i _ => line (fun w => z w i) hm hc)
  rw [sum_comm] at h
  simpa only [sum_comm (s := (univ : Finset (Fin d))) (t := arcInputs m),
    taxicab,wireLength,mul_sum] using h

theorem grid_with_tags {T : Type*} [Fintype T] (tag : Fin (m*m) → T)
    (hp : Set.InjOn (fun u => (z (.input u),tag u)) ↑(arcInputs m))
    {r : ℕ} (hr : 2 * (Fintype.card T * (2*r+1)^d) ≤ m*(m-1)) :
    m*(m-1)*(r+1) ≤ 124*wireLength C z := by
  rw [← card_arcInputs] at hr ⊢
  have h := (dispersion (arcInputs m) (fun u => z (.input u)) tag hp hr).trans
    (Nat.mul_le_mul_left 2 (grid_metric z hm hc))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (arcInputs m).card by
    rw [card_arcInputs]; exact Nat.mul_pos (by omega) (by omega))
  linarith only [h]

theorem grid (hp : Set.InjOn (fun u => z (.input u)) ↑(arcInputs m))
    {r : ℕ} (hr : 2 * (2*r+1)^d ≤ m*(m-1)) :
    m*(m-1)*(r+1) ≤ 124*wireLength C z :=
  grid_with_tags z hm hc (fun _ => ()) (fun _ hu _ hv he => hp hu hv (congrArg Prod.fst he))
    (by simpa using hr)

theorem grid_size (hp : Set.InjOn (fun u => z (.input u)) ↑(arcInputs m))
    {r R l : ℕ} (hr : 2 * (2*r+1)^d ≤ m*(m-1)) (hl : C.FanInAtMost l)
    (hR : ∀ p : C.Slot, taxicab (z (C.slotWire p)) (z (.gate p.1)) ≤ R) :
    m*(m-1)*(r+1) ≤ 124*l*R*C.size := by
  have hslots : Fintype.card C.Slot ≤ l * C.size := by
    simpa only [Circuit.Slot,Fintype.card_sigma,Fintype.card_fin,C.sum_outDeg] using
      C.sum_outDeg_le_of_fanInAtMost hl
  have he : edgeLength C z ≤ Fintype.card C.Slot * R := by
    simpa [edgeLength] using sum_le_card_nsmul univ _ R (fun p _ => hR p)
  refine (grid z hm hc hp hr).trans ?_
  have h := (wire_le_edges C z).trans (he.trans (Nat.mul_le_mul_right _ hslots))
  linarith only [h]

omit hc in
theorem plane_size {G : Circuit Boolean.signature (m*m) 1}
    (x : Wire (m*m) G.size → Fin 2 → ℕ)
    (hG : G.Computes Boolean.interpretation (single (directedHamiltonian m)))
    (hp : Set.InjOn (fun u => x (.input u)) ↑(arcInputs m))
    {R : ℕ} (hR : ∀ p : G.Slot, taxicab (x (G.slotWire p)) (x (.gate p.1)) ≤ R) :
    m*(m-1)*m ≤ 992*R*G.size := by
  have hr : 2*(2*(m/4)+1)^2 ≤ m*(m-1) := by
    have h := Nat.mul_le_mul (show 2*(2*(m/4)+1) ≤ m+2 by omega)
      (show 2*(m/4)+1 ≤ m-4 by omega)
    have h' := Nat.sub_add_cancel (show 4 ≤ m by omega)
    have h'' := Nat.sub_add_cancel (show 1 ≤ m by omega)
    nlinarith only [h,h',h'']
  have h := grid_size x hm hG hp hr G.fanInAtMost_two hR
  have h' := Nat.mul_le_mul_left (m*(m-1)) (show m ≤ 4*(m/4+1) by omega)
  linarith only [h,h']

end QGCT.Quantum.Placement
