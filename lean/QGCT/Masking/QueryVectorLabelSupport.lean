module

public import QGCT.Masking.QueryVectorSingleSlot

/-!
# Characterizing isomorphisms simultaneous in the choice of section
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}
namespace Fiber


open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic Matrix

variable {I L W : Type*} [Fintype W] [DecidableEq W]
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H

variable (t : CosetSection H)

local notation "V" => (Q → BitString n)


variable {F G : BitString n → BitString j}

def LabelSupport {I J K : Type*} [Zero K] (F G : I → J) (U : Matrix I I K) :=
  ∀ y x, U y x ≠ 0 → F x = G y

def labels (F : BitString n → BitString j) (x : I → BitString n) := F ∘ x

theorem relative_transport {U : GL V ℂ} (hu : UniformTransport h F G U) (π : BooleanFunction j) :
    U * relativeFrob h s (π ∘ F) = relativeFrob h s (π ∘ G) * U := by
  have hs : U * probeFrob h s (π ∘ F) = probeFrob h s (π ∘ G) * U := hu s π _
  have hz : Commute U (probeFrob h s (fun _ => false : BooleanFunction n)) :=
    hu s (fun _ => false) _
  rw [relativeFrob,relativeFrob,← mul_assoc,hs,mul_assoc,hz.inv_right.eq,mul_assoc]

theorem label_support {U : GL V ℂ} (hu : UniformTransport h F G U) :
    LabelSupport (labels F) (labels G) U.val := by
  intro y x hx
  funext i j
  obtain ⟨d,hd⟩ := single_section h i
  let π := fun z : BitString _ => z j
  have hh : U.val * (relativeFrob h d (π ∘ F)).val =
      (relativeFrob h d (π ∘ G)).val * U.val :=
    congrArg Units.val (relative_transport h d hu π)
  rw [relative_diag,relative_diag,activeSlots,hd] at hh
  have he := congrArg (fun A => A y x) hh
  rw [mul_diagonal,diagonal_mul,mul_comm (U.val y x)] at he
  have ht := mul_right_cancel₀ hx he
  simp only [phase,QGCT.Langlands.Arithmetic.walsh,prod_singleton,
    phaseSign_eq_iff,Function.comp_apply] at ht
  exact ht

theorem relative_of_labels {U : GL V ℂ} (hu : LabelSupport (labels F) (labels G) U.val)
    (π : BooleanFunction j) :
    U * relativeFrob h s (π ∘ F) = relativeFrob h s (π ∘ G) * U := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,relative_diag,relative_diag]
  ext y x
  rw [mul_diagonal,diagonal_mul]
  by_cases hx : U.val y x = 0
  · simp [hx]
  have he : (π ∘ F) ∘ x = (π ∘ G) ∘ y :=
    congrArg (fun u => π ∘ u) (hu y x hx)
  rw [phase,phase,he,mul_comm]

theorem uniform_iff (F G : BitString n → BitString j) (U : GL V ℂ) :
    UniformTransport h F G U ↔ LabelSupport (labels F) (labels G) U.val ∧
      ∀ s : CosetSection H, Commute U (probeFrob h s (fun _ => false : BooleanFunction n)) := by
  refine ⟨fun hu => ⟨label_support h hu,fun d => hu d (fun _ => false) _⟩,?_⟩
  rintro ⟨hu,hc⟩ d π γ
  have h₁ := relative_of_labels h d (U:=U) hu π
  have h₂ : U * probeFrob h d (π ∘ F) = probeFrob h d (π ∘ G) * U := by
    have he := congrArg (fun u => u * probeFrob h d (fun _ => false : BooleanFunction n)) h₁
    simp only [relativeFrob,mul_assoc,inv_mul_cancel, mul_one] at he
    rw [(hc d).eq,inv_mul_cancel_left] at he
    exact he
  let A := d.induce (probeParameter h (π ∘ F))
  let B := d.induce (probeParameter h (π ∘ G))
  have ht := (conjugate_iff_frob K p l A B U).mpr
    (show U * probeFrob h d (π ∘ F) * U⁻¹ = probeFrob h d (π ∘ G) by
      rw [h₂,mul_inv_cancel_right]) γ
  change U * A γ = B γ * U
  rw [← ht,inv_mul_cancel_right]

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
