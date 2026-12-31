module

public import QGCT.BooleanSemantics.CycleCounts
public import QGCT.BooleanSemantics.Rectangles
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Extension.Linear

/-!
# Rank of the Hamiltonian communication matrix

Take one cycle for each attainable pair of tail and head blocks. After a
linear extension of inclusion, crossing these cycles gives a lower triangular
submatrix with all diagonal entries one. This argument works over every field,
including the complex numbers, and for every partition of the arc coordinates.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open Equiv Finset Cslib
open Cslib.Circuits.IncidenceCNF (cycleFn)
open Cslib.ForMathlib.Equiv.Perm (matrixBits)
open Cslib.BitString (bitVal)

variable {n m : ℕ} {D : Finset (Fin (m * m))} {f : BooleanFunction (m * m)}

/-- All block pairs occurring on spanning cycles. -/
def cycleBlocks (D : Finset (Fin (m * m))) : Finset (Finset (Fin m) × Finset (Fin m)) :=
  (cyclesOn univ).image (blocks D)

theorem exists_cycleBlocks_reps (D : Finset (Fin (m * m))) :
    ∃ C : ↥(cycleBlocks D) → Perm (Fin m),
      (∀ a, (C a).IsCycleOn Set.univ) ∧ ∀ a, blocks D (C a) = a.val := by
  have hex (a : ↥(cycleBlocks D)) : ∃ σ, σ ∈ cyclesOn univ ∧ blocks D σ = a.val :=
    mem_image.mp a.property
  choose C hC him using hex
  exact ⟨C, fun a => mem_cyclesOn_univ.mp (hC a), him⟩

theorem RectangleCover.blocks_card_le {κ : Type*} [Fintype κ]
    (hc : RectangleCover D f κ) (hf : CycleSandwich f) :
    (cycleBlocks D).card ≤ Fintype.card κ := by
  obtain ⟨C, hC, him⟩ := exists_cycleBlocks_reps D
  have hinj : Function.Injective (fun a => blocks D (C a)) := by
    intro a b he
    exact Subtype.ext ((him a).symm.trans (he.trans (him b)))
  simpa only [Fintype.card_coe] using hc.blocks_le hf C hC hinj

theorem row_choose_le_blocks (A : Finset (Fin m)) :
    m.choose A.card - 1 ≤ (cycleBlocks (rowSplit A)).card := by
  let S := (univ.powersetCard A.card).erase A
  have hA : A ∈ univ.powersetCard A.card := mem_powersetCard.mpr ⟨subset_univ _, rfl⟩
  have hcard : S.card = m.choose A.card - 1 := by
    unfold S
    rw [card_erase_of_mem hA, card_powersetCard, card_univ, Fintype.card_fin]
  rw [← hcard]
  apply card_le_card_of_injOn (fun T => (A, T))
  · intro T hT
    obtain ⟨hne, hT⟩ := mem_erase.mp hT
    obtain ⟨σ, hσ, he⟩ := exists_cycle_image A T (mem_powersetCard.mp hT).2 hne
    exact mem_image.mpr ⟨σ, mem_cyclesOn_univ.mpr hσ, by simp [blocks, he]⟩
  · exact fun _ _ _ _ he => congrArg Prod.snd he

variable (K : Type*) [Field K]

/-- A communication matrix indexed by full inputs. Coordinates invisible
to a party simply duplicate rows or columns. -/
def cutMatrix (D : Finset (Fin n)) (f : BooleanFunction n) :
    Matrix (BitString n) (BitString n) K :=
  Matrix.of fun x y => bitVal K (f (mix D x y))

@[simp] theorem cutMatrix_apply (D : Finset (Fin n)) (f : BooleanFunction n)
    (x y : BitString n) : cutMatrix K D f x y = bitVal K (f (mix D x y)) := rfl

/-- The number of attainable block pairs lower-bounds matrix rank, without
any restriction on the cut or on the characteristic. -/
theorem blocks_card_le_rank (hf : CycleSandwich f) :
    (cycleBlocks D).card ≤ (cutMatrix K D f).rank := by
  obtain ⟨C, hC, him⟩ := exists_cycleBlocks_reps D
  let α := ↥(cycleBlocks D)
  let e : LinearExtension α ≃ α := Equiv.refl _
  let _ : Fintype (LinearExtension α) := Fintype.ofEquiv α e.symm
  let r : LinearExtension α → BitString (m * m) := fun a => matrixBits (C (e a))
  let M := (cutMatrix K D f).submatrix r r
  have htri : M.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hz : f (mix D (r i) (r j)) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have hle := blocks_le_of_mix (σ := C (e i)) (τ := C (e j)) (hf.2 _ h)
      rw [him, him] at hle
      have he : e j ≤ e i := hle
      have hlin : toLinearExtension (α := α) (e j) ≤ toLinearExtension (α := α) (e i) :=
        (toLinearExtension (α := α)).monotone he
      exact (not_le_of_gt hij) hlin
    change bitVal K (f (mix D (r i) (r j))) = 0
    simp [hz]
  have hd (i : LinearExtension α) : M.diag i ≠ 0 := by
    have he : mix D (r i) (r i) = r i := funext fun _ => by simp [mix]
    have h : f (r i) = true := by
      apply hf.1
      simp only [cycleFn, decide_eq_true_eq]
      exact ⟨C (e i), hC (e i), rfl⟩
    change bitVal K (f (mix D (r i) (r i))) ≠ 0
    simp [he, h]
  have hr : M.rank = Fintype.card (LinearExtension α) :=
    Matrix.rank_of_det_ne_zero (htri.det_ne_zero_iff.mpr hd)
  have hsub := (cutMatrix K D f).rank_submatrix_le_of_finite_width r r
  rw [hr, Fintype.card_congr e, Fintype.card_coe] at hsub
  exact hsub

theorem row_choose_le_rank (A : Finset (Fin m)) (hf : CycleSandwich f) :
    m.choose A.card - 1 ≤ (cutMatrix K (rowSplit A) f).rank :=
  (row_choose_le_blocks A).trans (blocks_card_le_rank K hf)

end QGCT.BooleanSemantics
