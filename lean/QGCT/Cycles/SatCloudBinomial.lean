module

public import QGCT.Cycles.SatCloudMajority
public import Mathlib.Data.Nat.Choose.Central

/-!
# An explicit quarter-cube criterion

Bounding the central strip in an even-dimensional cube gives a
square-root order threshold for strict tagged majorities.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace PolynomialPanel

theorem middle_square (s : ℕ) : (3*s+1)*s.centralBinom^2 ≤ 16^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (s+1)^2 by positivity)
    calc
      _ = (3*(s+1)+1)*((s+1)*(s+1).centralBinom)^2 := by ring
      _ = ((3*(s+1)+1)*(2*(2*s+1))^2)*s.centralBinom^2 := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ ((s+1)^2*16*(3*s+1))*s.centralBinom^2 :=
        Nat.mul_le_mul_right _ (by nlinarith [show 0 ≤ s by omega])
      _ = (s+1)^2*16*((3*s+1)*s.centralBinom^2) := by ring
      _ ≤ (s+1)^2*16*16^s := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem middle_strip (s r : ℕ) :
    2^(2*s) ≤ 2*(ball (2*s) r).card + (2*s-r-(r+1))*s.centralBinom := by
  let I := Fin (2*s)
  let B := ball (2*s) r
  let C := B.image fun S => Sᶜ
  let mid := Ico (r+1) (2*s-r)
  let X := fun j => powersetCard j (univ : Finset I)
  have h : (univ : Finset (Finset I)) ⊆ B ∪ C ∪ mid.biUnion X := by
    intro S _
    by_cases hs : S.card ≤ r
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hs⟩))
    by_cases ht : S.card < 2*s-r
    · exact mem_union_right _ (mem_biUnion.mpr ⟨S.card,mem_Ico.mpr ⟨by omega,ht⟩,
        mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩)
    have hc : Sᶜ ∈ B := mem_filter.mpr ⟨mem_univ _,by
      rw [card_compl,show Fintype.card I = 2*s from Fintype.card_fin _]
      omega⟩
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨Sᶜ,hc,compl_compl S⟩))
  have hm : (mid.biUnion X).card ≤ (2*s-r-(r+1))*s.centralBinom := by
    calc
      _ ≤ ∑ i ∈ mid, (X i).card := card_biUnion_le
      _ ≤ ∑ _ ∈ mid, s.centralBinom := by
        refine sum_le_sum fun i _ => ?_
        rw [show (X i).card = (2*s).choose i by simp [X,I]]
        exact Nat.choose_le_centralBinom i s
      _ = _ := by simp [mid]
  have hc : C.card ≤ B.card := card_image_le
  have hh := (card_le_card h).trans (card_union_le ..)
  have hu := card_union_le B C
  have he : (univ : Finset (Finset I)).card = 2^(2*s) := by simp [I]
  change _ ≤ 2*B.card + _
  omega

theorem quarter {s : ℕ} (hk : 4*(2*s-r-(r+1))^2 ≤ 3*s+1) :
    2^(2*s) ≤ 4*(ball (2*s) r).card := by
  have hs : 2*((2*s-r-(r+1))*s.centralBinom) ≤ 2^(2*s) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = (4*(2*s-r-(r+1))^2)*s.centralBinom^2 := by ring
      _ ≤ (3*s+1)*s.centralBinom^2 := Nat.mul_le_mul_right _ hk
      _ ≤ 16^s := middle_square s
      _ = _ := by rw [pow_mul,← pow_mul,show s*2=2*s by omega,pow_mul];ring
  have := middle_strip s r
  omega


theorem mixed_even {s m : ℕ} {F : BitString (2*s) → Word}
    (hl : ∀ u, (F u).length = m)
    (hp : ∀ u, F u ∈ sat.language ↔ bitParity u = true)
    (hF : Layout F) (h : Threshold f (QGCT.Relay.width m) k)
    (hk : k < 2*s) (hw : 4*(k+1)^2 ≤ 3*s+1) (hm : 2 ≤ m) (q : ℕ) :
    Mixed f m q := by
  let t := (2*s-k-1)/2
  have ht : k+2*t < 2*s := by unfold t;omega
  have hr : 2*s-t-(t+1) ≤ k+1 := by unfold t;omega
  exact mixed_panel hl hp hF h ht hm
    (quarter ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 2)).trans hw)) q

theorem tagged {m : ℕ} (hm : 8*factor m ≤ m)
    (h : Threshold f (QGCT.Relay.width m) k) (hw : 4*(k+1)^2 ≤ 3*size m+1)
    (q : ℕ) : Mixed f m q := by
  obtain ⟨p,z,he,_⟩ := every_length hm
  have hs : 2 ≤ m := by unfold factor at hm;omega
  have hk : k < 2*size m := by nlinarith
  refine mixed_even (F := fun u : BitString (2*size m) => probe p z u)
    (fun u => (panel_length ..).trans he) (fun u => parity_truth u)
    (probe_layout p z _ (by omega)) h hk hw hs q

end PolynomialPanel

end CloudGeometry

end QGCT.Cycles
