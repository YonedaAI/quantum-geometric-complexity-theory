module

public import QGCT.Cycles.BoundaryCube

/-!
# Square decomposition and the cost of two varying coordinates
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Signed

open Profiles

variable {I : Type*} [Fintype α] [DecidableEq α]

namespace Boundary

variable {T U V : Finset α} {i j : α} {c a : Weights α} {b : ℤ} {d : ℕ}

def square (f : Weights α) (i j : α) (U : Finset α) :=
  f U+f (insert i U)+(f (insert j U)+f (insert i (insert j U)))

omit [Fintype α] in
theorem sum_square (f : Weights α) (hi : i∉T) (hj : j∉T) (hne : i≠j) :
    ∑ U∈(insert j (insert i T)).powerset, f U =
      ∑ U∈T.powerset, square f i j U := by
  have hn : j∉insert i T := by simp [Ne.symm hne,hj]
  rw [sum_powerset_insert hn,sum_powerset_insert hi,sum_powerset_insert hi]
  simp only [square,Finset.sum_add_distrib,insert_comm j i]

def score (b x : ℤ) := |x|+|x-b|

def Valid (b x : ℤ) := x=0 ∨ x=b

theorem score_pos (hb : |b|=1) (x : ℤ) : 1 ≤ score b x := by
  simp only [score,abs_eq_max_neg] at *
  omega

theorem score_gap (hb : |b|=1) {x : ℤ} (hx : ¬Valid b x) : 3 ≤ score b x := by
  simp only [score,Valid,abs_eq_max_neg] at *
  omega

theorem score_square (hb : |b|=1) {x y z w : ℤ} (hy : x≠y) (hz : x≠z)
    (he : x+w=y+z) : 6 ≤ score b x+score b y+(score b z+score b w) := by
  have hx' := score_pos hb x
  have hy' := score_pos hb y
  have hz' := score_pos hb z
  have hw' := score_pos hb w
  by_contra hn
  have good (u : ℤ) (hu : score b u<3) : Valid b u := Classical.byContradiction
    (fun h : ¬ Valid b u => (not_le.mpr hu) (score_gap hb h))
  have h₁ := good x (by omega)
  have h₂ := good y (by omega)
  have h₃ := good z (by omega)
  have h₄ := good w (by omega)
  unfold Valid at *
  omega

/-- The change from adding a coordinate is independent of the base point. -/
def Affine (T : Finset α) (f : Weights α) (a : α → ℤ) :=
  ∀ i∈T, ∀ X⊆T, i∉X → f X-f (insert i X)=a i

variable {f : Weights α} {u : α → ℤ}

def Small (T : Finset α) (f : Weights α) (b : ℤ) :=
  2*(∑ X∈T.powerset, score b (f X)) < 3*2^T.card

omit [Fintype α] in
theorem Affine.unique (h : Affine T f u) (hb : |b|=1) (hs : Small T f b)
    (hi : i∈T) (hj : j∈T) (hu : u i≠0) (hv : u j≠0) : i=j := by
  by_contra hn
  let R := (T.erase j).erase i
  have h₁ : i∉R := notMem_erase _ _
  have h₂ : j∉R := fun he => notMem_erase _ _ (mem_erase.mp he).2
  have ht : insert j (insert i R)=T := by
    unfold R
    rw [insert_erase (mem_erase.mpr ⟨hn,hi⟩),insert_erase hj]
  have hc : T.card=R.card+2 := by
    rw [← ht,card_insert_of_notMem (by simp [Ne.symm hn,h₂]),card_insert_of_notMem h₁]
  let F := fun U => score b (f U)
  have hl : ∑ _∈R.powerset, (6:ℤ) ≤ ∑ U∈R.powerset, square F i j U := by
    apply sum_le_sum
    intro X hx
    have hX := mem_powerset.mp hx
    have h₃ : i∉X := notMem_mono hX h₁
    have h₄ : j∉X := notMem_mono hX h₂
    have h₅ : X⊆T := hX.trans ((erase_subset _ _).trans (erase_subset _ _))
    have hx₁ := h i hi X h₅ h₃
    have hx₂ := h j hj X h₅ h₄
    have hx₃ := h i hi (insert j X) (insert_subset hj h₅) (by simp [hn,h₃])
    apply score_square hb <;> omega
  rw [← sum_square F h₁ h₂ hn,ht,sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,
    Nat.cast_ofNat] at hl
  change 2*(∑ X∈T.powerset, F X)<3*2^T.card at hs
  rw [hc,pow_add] at hs
  omega

omit [Fintype α] in
theorem Affine.evaluate (h : Affine T f u) (hx : U⊆T) :
    f U = f ∅ - ∑ i∈U, u i := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    obtain ⟨hi',hu⟩ := insert_subset_iff.mp hx
    rw [sum_insert hi]
    have hh := h i hi' U hu hi
    have h' := ih hu
    omega

end Boundary

end Signed

end Switching

end QGCT.Cycles
