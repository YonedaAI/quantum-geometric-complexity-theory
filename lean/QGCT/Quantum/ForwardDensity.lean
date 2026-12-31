module

public import QGCT.Quantum.ForwardBackbone
public import QGCT.Quantum.ArcDensity
public import QGCT.Quantum.HamiltonianDAG
import Mathlib.Tactic.Linarith

/-!
# Positioning the full forward triangle

Average over the action on ordered pairs. The leading density is
one half, while a short descending backbone and clean reserve protect
the residual circuit.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib QGCT.BooleanSemantics

namespace QGCT.Quantum.Backbone

variable {m k : ℕ}

lemma forward_residual (hm : 3*k+4 < m) :
    m*m ≤ (freeArcs m k).card + (7*k+12)*m := by
  have h := product_gap m (3*k+4) (4*k+8)
  rw [show 3*k+4 + (4*k+8) = 7*k+12 by omega] at h
  exact h.trans (Nat.add_le_add_right (card_free hm) _)

lemma forward_nonempty (hm : 14*k+24 < m) : (forward m k).card < (freeArcs m k).card := by
  have hh : 3*k+4 < m := by omega
  have hu : 2*(forward m k).card ≤ m*m := by
    rw [forward_card hh]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hlt := Nat.mul_lt_mul_of_pos_right hm (show 0 < m by omega)
  have := forward_residual hh
  linarith only [hu,hlt,this]

theorem forward_candidates (hm : 3*k+4 < m) {D : Finset (Fin (m*m))} (hd : D ⊆ arcInputs m) :
    ∃ ρ : Perm (Fin m), D.card ≤
      2 * (D.filter fun i => relabel ρ i ∈ forward m k).card + (6*k+9)*m := by
  have hb : forward m k ⊆ arcInputs m := by
    intro i hi
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
    exact mem_image.mpr ⟨(a,b),mem_activeArcs.mpr ⟨(mem_forward.mp hi).2.ne,mem_univ _⟩,rfl⟩
  obtain ⟨ρ,hρ⟩ := density_relabel hd hb
  have hx : (arcInputs m).card ≤ m*m := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hpos : 0 < m := by omega
  refine ⟨ρ,Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hpos hpos)⟩
  have h₁ := hρ.trans (Nat.mul_le_mul_right _ hx)
  have h₂ := Nat.mul_le_mul_left ((6*k+9)*m) ((card_le_card hd).trans hx)
  have h₃ : m*m ≤ 2*(forward m k).card + (6*k+9)*m := by
    rw [forward_card hm,← show 3*k+4+(3*k+5) = 6*k+9 by omega]
    exact product_gap _ _ _
  linarith only [h₁,h₂,Nat.mul_le_mul_left D.card h₃]

theorem forward_transport (hm : 3*k+4 < m) (ρ : Perm (Fin m))
    {S : Finset (Fin (m*m))} (hs : S.image (relabel ρ) ⊆ forward m k) (z : BitString (m*m)) :
    ∃ E, E.card + S.card = (freeArcs m k).card ∧
      ZeroResilient (Elimination.restrict (directedHamiltonian m) S z) E k := by
  let e := relabel ρ
  have hr := forward_survives hm hs (z ∘ e.symm)
  have he : ∀ x, Elimination.restrict (directedHamiltonian m) (S.image e) (z ∘ e.symm)
      (x ∘ e.symm) = Elimination.restrict (directedHamiltonian m) S z x := by
    intro x
    rw [Elimination.restrict,mix_transport,invariant]
    rfl
  refine ⟨_,?_,hr.transport e he⟩
  rw [card_image_of_injective _ e.symm.injective,← card_image_of_injective S e.injective]
  exact card_sdiff_add_card_eq_card (hs.trans (forward_subset _ _))

end QGCT.Quantum.Backbone
