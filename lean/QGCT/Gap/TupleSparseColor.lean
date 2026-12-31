module

public import QGCT.Gap.TupleBundleSharp

/-!
# Coloring sparse rows

For a fixed inactive label i, less than half or exactly half
of all colorings can identify i with an active label if the
number of colors is at least twice the row weight. This is
a finite counting argument.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Sparse

variable {v : Fin k → BooleanFunction n} {q R t : ℕ}
  {i j : Fin k} {x : BitString n}


abbrev Color (k q : ℕ) := Fin k → Fin q

def row (v : Fin k → BooleanFunction n) (x : BitString n) :=
  univ.filter fun i => v i x = true

def Weight (v : Fin k → BooleanFunction n) (t : ℕ) := ∀ x, (row v x).card ≤ t

def equal (q : ℕ) (i j : Fin k) := univ.filter fun f : Color k q => f i = f j

def bad (v : Fin k → BooleanFunction n) (q : ℕ) (i : Fin k) (x : BitString n) :=
  (row v x).biUnion fun j => equal q i j

@[simp] theorem active : i ∈ row v x ↔ v i x = true := by simp [row]

@[simp] theorem collision {f : Color k q} :
    f ∈ bad v q i x ↔ ∃ j, v j x = true ∧ f i = f j := by simp [bad,equal]

theorem matching (q : ℕ) (hne : i ≠ j) :
    (equal q i j).card * q ≤ Fintype.card (Color k q) := by
  let a : (↥(equal q i j) × Fin q) → Color k q :=
    fun p => Function.update p.1.val i p.2
  have hi : Function.Injective a := by
    rintro ⟨f,c⟩ ⟨g,d⟩ h
    change Function.update f.val i c = Function.update g.val i d at h
    have he (l : Fin k) (hl : l ≠ i) : f.val l = g.val l := by
      simpa only [Function.update_of_ne hl] using congrFun h l
    have hf := (mem_filter.mp f.property).2
    have hg := (mem_filter.mp g.property).2
    apply Prod.ext
    · apply Subtype.ext
      funext l
      by_cases hl : l = i
      · subst l
        exact hf.trans ((he j hne.symm).trans hg.symm)
      exact he l hl
    exact show c = d by simpa using congrFun h i
  simpa using Fintype.card_le_of_injective a hi

theorem half (hv : Weight v t) (hq : 2*t ≤ q) (hp : 0 < q) (hi : v i x = false) :
    2 * (bad v q i x).card ≤ Fintype.card (Color k q) := by
  let A := Fintype.card (Color k q)
  have hu : (bad v q i x).card * q ≤ t*A := by
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    have h j (hj : j ∈ row v x) := matching q (show i ≠ j from fun he =>
      Bool.false_ne_true (hi.symm.trans (he.symm ▸ active.mp hj)))
    have hh := sum_le_sum h
    rw [sum_const,nsmul_eq_mul] at hh
    exact hh.trans (Nat.mul_le_mul_right _ (hv x))
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [Nat.mul_assoc]
  apply (Nat.mul_le_mul_left 2 hu).trans
  rw [← Nat.mul_assoc,Nat.mul_comm A q]
  exact Nat.mul_le_mul_right _ hq

end Sparse

end QGCT.Gap.Tuple