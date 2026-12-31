module

public import QGCT.Gap.ZoneBarrier

/-!
# A family requiring one extra empty slot in the width-limited system

On d+1 input bits take all d negated pairwise conjunctions of
a central coordinate with a leaf. No member can be produced in
one step from the others, even allowing all input projections.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Zone.Star

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {D : Set (Pool n)} {p q : Pool n → ℚ} {r a : ℚ}

open Balance (paid mem_paid paid_inputs)

variable {i j : Fin d}

def arm (i : Fin d) : BooleanFunction (d+1) := fun x => !(x 0 && x i.succ)

def all (d : ℕ) : BitString (d+1) := fun _ => true

def off (i : Fin d) : BitString (d+1) := fun j => decide (j ≠ i.succ)

def family (d : ℕ) := univ.image (arm (d:=d))

@[simp] theorem arm_all (i : Fin d) : arm i (all d) = false := rfl

@[simp] theorem arm_off (i : Fin d) : arm i (off i) = true := by simp [arm,off]

theorem other (he : j ≠ i) : arm j (off i) = false := by simp [arm,off,he,Ne.symm (Fin.succ_ne_zero i)]

theorem injective (d : ℕ) : Function.Injective (arm (d:=d)) := by
  intro i j he
  by_contra h
  have hh := congrFun he (off i)
  rw [arm_off,other (Ne.symm h)] at hh
  contradiction

theorem not_input (i : Fin d) : arm i ∉ inputs (d+1) := by
  rintro ⟨j,hj⟩
  exact (by decide : true ≠ false) (congrFun hj (all d))

theorem paid_family (d : ℕ) : paid (family d : Pool (d+1)) = family d := by
  ext f
  rw [mem_paid,mem_coe]
  refine ⟨And.left,fun hf => ⟨hf,?_⟩⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp hf
  exact not_input j

theorem size (d : ℕ) : (family d).card = d := by simp [family,card_image_of_injective _ (injective d)]

theorem overlap (i : Fin d) {f : BooleanFunction (d+1)}
    (hf : f ∈ (family d : Pool (d+1)) ∪ inputs (d+1)) :
    ∃ x, arm i x = f x := by
  rcases hf with hf|⟨j,rfl⟩
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    exact ⟨all d,rfl⟩
  by_cases hj : j = 0
  · exact ⟨fun k => decide (k = 0),by simp [arm,hj]⟩
  exact ⟨fun k => decide (k ≠ 0),by simp [arm,hj]⟩

theorem nonincrease (i : Fin d) {f : BooleanFunction (d+1)}
    (hf : f ∈ (family d : Pool (d+1)) ∪ inputs (d+1)) (he : f ≠ arm i) :
    f (off i) ≤ f (all d) := by
  rcases hf with hf|⟨j,rfl⟩
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    rw [other (show j ≠ i from fun h => he (h ▸ rfl)),arm_all]
  exact Bool.le_true _

theorem and_mono {a b c d : Bool} (h : a ≤ b) (g : c ≤ d) :
    (a && c) ≤ (b && d) := by cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem or_mono {a b c d : Bool} (h : a ≤ b) (g : c ≤ d) :
    (a || c) ≤ (b || d) := by cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem locked (hd : 0 < d) : Locked (family d : Pool (d+1)) where
  initial := by
    intro he
    let i : Fin d := ⟨0,hd⟩
    exact not_input i (he (mem_image_of_mem arm (mem_univ i)))
  last := by
    intro o v hv ho
    obtain ⟨i,_,hi⟩ := mem_image.mp ho
    by_contra! he
    have hn (j) := nonincrease i (hv j) (by rw [hi]; exact he j : v j ≠ arm i)
    suffices arm i (off i) ≤ arm i (all d) by
      rw [arm_off,arm_all] at this
      exact (by decide : ¬ true ≤ false) this
    rw [hi]
    cases o with
    | const => exact le_rfl
    | and => exact and_mono (hn 0) (hn 1)
    | or => exact or_mono (hn 0) (hn 1)
    | not =>
      obtain ⟨x,hx⟩ := overlap i (hv 0)
      rw [hi] at hx
      change (!(v 0 x)) = v 0 x at hx
      simp at hx

theorem impossible (hd : 0 < d) (hn : 0 < N) (c : ℕ) :
    ¬ Run (moves (narrow (d+1) d)) (N • {∅}) (N • {(family d : Pool (d+1))}) c :=
  (locked hd).cannot_complete (by rw [paid_family,size]) hn

end QGCT.Gap.Library.Zone.Star
