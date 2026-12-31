module

public import QGCT.Quantum.SparseBackbone

/-!
# Almost two gates per directed Hamiltonian input

The sparse support gives many variables simultaneously resilient to
arbitrary deletions and to k further arbitrary fixes. Counting components
and eliminating gates then give an unrestricted size bound approaching
twice the number of graph coordinates.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.ForMathlib.Equiv.Perm (matrixBits matrixBits_finProdFinEquiv)
open QGCT.BooleanSemantics

namespace QGCT.Quantum

variable {m k : ℕ}

/-- Any subset of the removable coordinates can be set to false.
Even under k additional arbitrary fixes, each remaining removable
coordinate is essential. -/
theorem hamiltonian_zeroResilient (hm : 3*k+4 < m) :
    ZeroResilient (directedHamiltonian m) (Backbone.freeArcs m k) k := by
  intro U hu e he R hr hcard z
  obtain ⟨he, heu⟩ := mem_sdiff.mp he
  obtain ⟨⟨i,j⟩, ha, rfl⟩ := mem_image.mp he
  have hij : i ≠ j := by
    rintro rfl
    exact (Backbone.mem_removable.mp ha).2.2 ⟨le_rfl, Nat.le_add_right _ _⟩
  let A := R.image (fun x => (finProdFinEquiv.symm x : Arc m).1)
  let H := R.image (fun x => (finProdFinEquiv.symm x : Arc m).2)
  have hAH {p q : Fin m} (h : finProdFinEquiv (p,q) ∈ R) : p ∈ A ∧ q ∈ H := by
    constructor
    · exact mem_image.mpr ⟨_, h, by rw [Equiv.symm_apply_apply]⟩
    · exact mem_image.mpr ⟨_, h, by rw [Equiv.symm_apply_apply]⟩
  obtain ⟨π, hπ, he, hav, hback⟩ := Backbone.witness hm hij A H
    (card_image_le.trans hcard) (card_image_le.trans hcard)
  let x := mix R z (matrixBits π)
  let y : BitString (m*m) := Function.update x (finProdFinEquiv (i,j)) false
  have hx : Elimination.restrict (directedHamiltonian m) U (fun _ => false) x = true := by
    apply directedHamiltonian_iff.mpr
    refine ⟨π, hπ, fun p => ?_⟩
    have h : finProdFinEquiv (p,π p) ∉ R := by
      intro hp
      by_cases hpi : p = i
      · exact hr (by simpa only [hpi, he] using hp)
      · exact hav p (hAH hp).1 hpi (hAH hp).2
    have h' : finProdFinEquiv (p,π p) ∉ U := by
      intro hp
      by_cases hpi : p = i
      · exact heu (by simpa only [hpi, he] using hp)
      · exact hback p hpi (Backbone.mem_free.mp (hu hp))
    simp [x, mix, h, h', matrixBits_finProdFinEquiv]
  refine ⟨x, y, fun l hl => by simp [x, mix, hl],
    fun l hl => (Function.update_of_ne hl _ _).symm, fun h => ?_⟩
  obtain ⟨ρ, _, hρ⟩ := directedHamiltonian_iff.mp (h.symm.trans hx)
  have hρi : ρ i ≠ j := by
    intro h
    have h' := hρ i
    simp [h, y, mix] at h'
  have hprev (p : Fin m) (hp : π p ≠ ρ p) : p ∈ A ∧ ρ p ∈ H := by
    apply hAH
    by_contra hn
    have hne : finProdFinEquiv (p,ρ p) ≠ finProdFinEquiv (i,j) := by
      intro h
      obtain ⟨hpi, hpj⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
      exact hρi (hpi ▸ hpj)
    have hs := hρ p
    simp [mix, y, Function.update_of_ne hne, x, hn, matrixBits_finProdFinEquiv, hp] at hs
  have h₁ : π i ≠ ρ i := fun h => hρi (h.symm.trans he)
  obtain ⟨p, hp⟩ := π.surjective (ρ i)
  have hpi : p ≠ i := fun h => h₁ (h ▸ hp)
  have h₂ : π p ≠ ρ p := fun h => hpi (ρ.injective (h.symm.trans hp))
  exact hav p (hprev p h₂).1 hpi (hp.symm ▸ (hprev i h₁).2)

/-- A finite bound with a free integral parameter k. No constraints on
the size, depth, fanout, partition, schedule, or use of negations. -/
theorem hamiltonian_sparse_complexity (hk : 1 ≤ k) (hm : 3*k+4 < m) :
    (2*k+1) * ((m-(3*k+4)) * (m-(4*k+8))) ≤
      (k+1) * (complexity interpretation (single (directedHamiltonian m)) + 2) := by
  have h := (hamiltonian_zeroResilient hm).complexity_bound hk
  apply (Nat.mul_le_mul_left _ (Backbone.card_free hm)).trans
  rw [← Nat.mul_assoc, show (k+1)*2 = 2*k+1+1 by omega, Nat.add_mul, Nat.one_mul] at h
  exact Nat.le_of_add_le_add_right h

lemma product_gap (m a b : ℕ) : m*m ≤ (m-a)*(m-b) + (a+b)*m := by
  have h₁ := Nat.mul_le_mul_right m (show m ≤ m-a+a by omega)
  have h₂ := Nat.mul_le_mul_left (m-a) (show m ≤ m-b+b by omega)
  have h₃ := Nat.mul_le_mul_right b (show m-a ≤ m by omega)
  rw [Nat.add_mul] at h₁
  rw [Nat.mul_add] at h₂
  rw [Nat.add_mul, Nat.mul_comm b m]
  omega

/-- For each positive k, the coefficient 2 - 2/(k+1) holds for all
m at least (2k+1)(7k+12)+2, with no additive loss. -/
theorem hamiltonian_near_two (hk : 1 ≤ k) (hm : (2*k+1)*(7*k+12)+2 ≤ m) :
    2*k * (m*m) ≤ (k+1) * complexity interpretation (single (directedHamiltonian m)) := by
  have hbase : 7*k+12 ≤ (2*k+1)*(7*k+12) := Nat.le_mul_of_pos_left _ (by omega)
  have hlarge : 3*k+4 < m := by omega
  have h := hamiltonian_sparse_complexity hk hlarge
  have hgap := product_gap m (3*k+4) (4*k+8)
  rw [show 3*k+4+(4*k+8) = 7*k+12 by omega] at hgap
  have hgap' := Nat.mul_le_mul_left (2*k+1) hgap
  rw [Nat.mul_add, ← Nat.mul_assoc (2*k+1) (7*k+12)] at hgap'
  rw [Nat.add_mul (2*k) 1, Nat.one_mul] at hgap'
  rw [Nat.mul_add (k+1) _ 2] at h
  have hm' := Nat.mul_le_mul_right m hm
  rw [Nat.add_mul] at hm'
  omega

theorem hamiltonian_near_two_size {C : Circuit signature (m*m) 1} (hk : 1 ≤ k) (hm : (2*k+1)*(7*k+12)+2 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    2*k * (m*m) ≤ (k+1) * C.size :=
  (hamiltonian_near_two hk hm).trans (Nat.mul_le_mul_left _ (complexity_le_of_computes C hc))

end QGCT.Quantum
