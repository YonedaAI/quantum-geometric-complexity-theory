module

public import QGCT.Gap.BranchRows

/-!
# When a binary gate disappears under restrictions

Both cofactor gates vanish at a literal. Such a merge cannot by
itself make the mixed test true everywhere. A new strong test
requires at least one vanishing gate. Creating the strong test
everywhere at once requires two vanishing gates.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Branch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {x : BitString n} {f g : BooleanFunction (n+1)} {a s : Bool}

/-- The absorbing value selects AND (false) or OR (true). -/
def merge (s : Bool) (f g : BooleanFunction (n+1)) : BooleanFunction (n+1) := fun y =>
  if s then f y || g y else f y && g y

theorem merge_comm (s : Bool) (f g : BooleanFunction (n+1)) :
    merge s f g = merge s g f := by
  funext z
  cases s <;> simp [merge,Bool.and_comm,Bool.or_comm]

theorem merge_const (s : Bool) {b : Bool} (h : cof a f = fun _ => b) (g : BooleanFunction (n+1)) :
    cof a (merge s f g) = if b = s then (fun _ => s) else cof a g := by
  funext z
  change (if s then cof a f z || cof a g z else cof a f z && cof a g z) = _
  rw [h]
  cases b <;> cases s <;> rfl

theorem flat_merge (s : Bool) (hf : Flat a f) (hg : Flat a g) :
    Flat a (merge s f g) := by
  obtain ⟨b,hb⟩ := hf
  obtain ⟨c,hc⟩ := hg
  simp only [Flat,merge_const s hb,hc]
  split <;> exact ⟨_,rfl⟩

theorem flat_literal (s : Bool) (h : Literal f ∨ Literal g) :
    ∃ a, Flat a (merge s f g) := by
  rcases h with hf | hg
  · obtain ⟨a,ha⟩ := literal_stuck hf s
    exact ⟨a,s,by simp [merge_const s ha]⟩
  obtain ⟨a,ha⟩ := literal_stuck hg s
  exact ⟨a,s,by rw [merge_comm]; simp [merge_const s ha]⟩

theorem change_parent (h : Change x (merge s f g)) :
    Change x f ∨ Change x g := by
  by_contra! hh
  apply h
  change (if s then cof false f x || cof false g x else cof false f x && cof false g x) =
    (if s then cof true f x || cof true g x else cof true f x && cof true g x)
  rw [not_ne_iff.mp hh.1,not_ne_iff.mp hh.2]

def loss (a : Bool) (f g : BooleanFunction (n+1)) : ℕ :=
  if Flat a f ∨ Flat a g then 1 else 0

def losses (f g : BooleanFunction (n+1)) := loss false f g + loss true f g

theorem loss_le (a : Bool) (f g : BooleanFunction (n+1)) : loss a f g ≤ 1 := by
  unfold loss
  split <;> decide

theorem losses_literal (h : Literal f ∨ Literal g) : losses f g = 2 := by
  rcases h with hf | hg
  · simp [losses,loss,hf.1]
  simp [losses,loss,hg.1]

theorem strong_new (h : Strong x (merge s f g)) (hf : ¬Strong x f) (hg : ¬Strong x g) :
    0 < losses f g := by
  by_contra! hh
  have he (a) : ¬Flat a f ∧ ¬Flat a g := by
    have hv : loss a f g = 0 := by cases a <;> unfold losses at hh <;> omega
    simpa [loss] using hv
  rcases change_parent h.1 with hu | hu
  · exact hf ⟨hu,fun a => (he a).1⟩
  exact hg ⟨hu,fun a => (he a).2⟩

theorem strong_all (h : ∀ x, Strong x (merge s f g))
    (hf : ∀ x, ¬Strong x f) (hg : ∀ x, ¬Strong x g) (a : Bool) : Flat a f ∨ Flat a g := by
  by_contra! he
  let y : BitString n := fun _ => false
  have aux (u v : BooleanFunction (n+1))
      (hu : ¬Flat a u) (hv : ¬Flat a v)
      (pu : ∀ x, ¬Strong x u) (pv : ∀ x, ¬Strong x v)
      (ht : ∀ x, Strong x (merge s u v)) (hy : Change y u) : False := by
    have hx : ∃ b, Flat b u := by
      by_contra! hx
      exact pu y ⟨hy,hx⟩
    obtain ⟨b,hb⟩ := hx
    have hn : a ≠ b := by rintro rfl; exact hu hb
    have hm : ∀ c, ¬Flat c v := by
      intro c
      have hor : c = a ∨ c = b := by cases a <;> cases b <;> cases c <;> simp_all
      rcases hor with rfl | rfl
      · exact hv
      exact fun hc => (ht y).2 c (flat_merge s hb hc)
    have hall : ∀ x, Change x u := fun z => (change_parent (ht z).1).resolve_right
      (fun hz => pv z ⟨hz,hm⟩)
    exact hu (flat_all hb hall a)
  rcases change_parent (h y).1 with hy | hy
  · exact aux f g he.1 he.2 hf hg h hy
  exact aux g f he.2 he.1 hg hf (by rw [merge_comm]; exact h) hy

theorem losses_strong_all (h : ∀ x, Strong x (merge s f g))
    (hf : ∀ x, ¬Strong x f) (hg : ∀ x, ¬Strong x g) : losses f g = 2 := by
  simp [losses,loss,strong_all h hf hg]

end QGCT.Gap.Slices.Branch
