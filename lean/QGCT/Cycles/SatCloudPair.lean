module

public import QGCT.Cycles.SatCloudLayout

/-!
# A monochromatic edge in every large panel face

An unrestricted number of local real-valued observations may be
combined by a single threshold. No assumption on coefficient size or
on the uniformity of observations across lengths is needed.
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

def Threshold (f : Word → Bool) (n k : ℕ) :=
  ∃ m : ℕ, ∃ g : Fin m → Word → ℝ,
    (∀ i, Reads n k (g i)) ∧
    ∀ x : Word, x.length = n → (f x = true ↔ 0 < ∑ i, g i x)

def orientation (b : Bool) : ℝ := if b then 1 else -1

theorem cancel (v : BitString d → Bool) (g : BitString d → ℝ) (j : Fin d)
    (hv : ∀ z, v (flip j z) ≠ v z) (hg : ∀ z, g (flip j z) = g z) :
    ∑ z, orientation (v z) * g z = 0 := by
  let t (z) := orientation (v z) * g z
  have ha (z) : t (flip j z) = -t z := by
    have he : orientation (v (flip j z)) = -orientation (v z) := by
      have h := hv z
      cases h₁ : v (flip j z) <;> cases h₂ : v z <;> simp_all [orientation]
    unfold t
    rw [he,hg,neg_mul]
  have he := Equiv.sum_comp (flip_twice j).toPerm t
  change (∑ z, t (flip j z)) = ∑ z, t z at he
  simp only [ha,sum_neg_distrib] at he
  change ∑ z, t z = 0
  linarith

theorem Threshold.edge (h : Threshold f n k) {F : BitString (k+1) → Word}
    (hF : Layout F) (hl : ∀ u, (F u).length = n) :
    ∃ j u, f (F (flip j u)) = f (F u) := by
  obtain ⟨m,g,hr,hs⟩ := h
  by_contra! he
  let t (u) := orientation (f (F u)) * ∑ i, g i (F u)
  have hz : ∑ u, t u = 0 := by
    simp only [t,mul_sum]
    rw [sum_comm]
    refine sum_eq_zero (fun i _ => ?_)
    obtain ⟨j,hj⟩ := (hr i).missed hF hl
    exact cancel (fun u => f (F u)) (fun u => g i (F u)) j (he j) hj
  have hn (u) : 0 ≤ t u := by
    by_cases hu : f (F u) = true
    · simpa [t,orientation,hu] using ((hs _ (hl _)).mp hu).le
    simpa [t,orientation,hu] using le_of_not_gt (mt (hs _ (hl u)).mpr hu)
  have ht : ∃ u, f (F u) = true := by
    by_contra! ht
    let v : BitString (k+1) := fun _ => false
    exact he 0 v ((Bool.eq_false_iff.mpr (ht _)).trans (Bool.eq_false_iff.mpr (ht _)).symm)
  obtain ⟨u,hu⟩ := ht
  have hp : 0 < t u := by simpa [t,orientation,hu] using (hs _ (hl _)).mp hu
  exact hz.not_gt (sum_pos' (fun v _ => hn v) ⟨u,mem_univ _,hp⟩)

def Pair (f : Word → Bool) (F : BitString (k+1) → Word) (u : BitString (k+1)) (j : Fin (k+1)) :=
  F u ∈ sat.language ∧ F (flip j u) ∉ sat.language ∧ f (F (flip j u)) = f (F u)

theorem varying_opposite (p q : ℕ) (v : BitString r) (j : Fin (k+1)) (u : BitString (k+1)) :
    varying k p q v (flip j u) ∈ sat.language ↔ varying k p q v u ∉ sat.language := by
  rw [varying_truth,not_congr (varying_truth ..),parity_flip]
  cases bitParity u <;> cases bitParity v <;> decide

theorem Threshold.pair (h : Threshold f (length (k+1+r) p q) k) (v : BitString r) :
    ∃ u j, Pair f (varying k p q v) u j := by
  obtain ⟨j,u,he⟩ := h.edge (varying_layout k p q v) (varying_length k p q v)
  by_cases hu : varying k p q v u ∈ sat.language
  · exact ⟨u,j,hu,mt (varying_opposite ..).mp (not_not.mpr hu),he⟩
  exact ⟨flip j u,j,(varying_opposite ..).mpr hu,
    by rwa [flip_twice _ _],by rw [flip_twice _ _];exact he.symm⟩

end CloudGeometry

end QGCT.Cycles
