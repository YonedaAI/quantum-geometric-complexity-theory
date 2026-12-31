module

public import QGCT.Gap.BranchProject

/-!
# Accounting for both restrictions of a simultaneous computation

A literal merger supplies one mixed credit. A nonliteral merger
supplies one strong credit per vanishing cofactor gate. Keeping the
two credits separate permits independent integer rounding.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Branch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n c d : ℕ} {A B C : State n} {S T : Pool (n+1)} {f g : BooleanFunction (n+1)}

def Split (A B : State n) (c : ℕ) : Prop :=
  ∃ l r u v, Run (binRules n) (view false A) (view false B) l ∧
    Run (binRules n) (view true A) (view true B) r ∧
    Fee Mixed A B u ∧ Fee Strong A B v ∧ l+r+2*u+v ≤ 2*c

theorem Split.zero (hr : ∀ a, Run (binRules n) (view a A) (view a B) 0)
    (hm : Fee Mixed A B 0) (hs : Fee Strong A B 0) : Split A B 0 :=
  ⟨_,_,_,_,hr false,hr true,hm,hs,le_rfl⟩

theorem Split.zero_pool (hr : ∀ a, Run (binRules n) {side a S} {side a T} 0)
    (hm : ∀ x, Has Mixed x T → Has Mixed x S)
    (hs : ∀ x, Has Strong x T → Has Strong x S) : Split {S} {T} 0 :=
  Split.zero (by simpa only [view_single] using hr) (Fee.zero_single hm) (Fee.zero_single hs)

theorem Split.refl (A : State n) : Split A A 0 :=
  Split.zero (fun _ => .refl _) (Fee.zero (fun _ => le_rfl)) (Fee.zero (fun _ => le_rfl))

theorem Split.trans (h : Split A B c) (k : Split B C d) : Split A C (c+d) := by
  obtain ⟨_,_,_,_,hl,hr,hu,hv,hc⟩ := h
  obtain ⟨_,_,_,_,kl,kr,ku,kv,kd⟩ := k
  exact ⟨_,_,_,_,hl.trans kl,hr.trans kr,hu.trans ku,hv.trans kv,by omega⟩

theorem Split.right (h : Split A B c) (Z : State n) : Split (A+Z) (B+Z) c := by
  obtain ⟨l,r,u,v,hl,hr,hu,hv,hc⟩ := h
  exact ⟨l,r,u,v,by rw [view_add,view_add]; exact hl.right _,
    by rw [view_add,view_add]; exact hr.right _,hu.right Z,hv.right Z,hc⟩

theorem split_merge (s : Bool) (hf : f ∈ S) (hg : g ∈ S) :
    Split {S} {insert (merge s f g) S} 1 := by
  have proj (a) : Run (binRules n) (view a {S}) (view a {insert (merge s f g) S})
      (1-loss a f g) := by
    simpa only [view_single] using co_merge a s hf hg
  have he : 1-loss false f g+(1-loss true f g)+losses f g = 2 := by
    unfold losses
    have := loss_le false f g
    have := loss_le true f g
    omega
  by_cases hl : Literal f ∨ Literal g
  · obtain ⟨a,ha⟩ := flat_literal s hl
    refine ⟨_,_,1,0,proj false,proj true,Fee.add_wire (fun _ _ _ => Nat.one_pos) ?_,
      Fee.add_wire ?_ ?_,by have := losses_literal hl; omega⟩
    · intro hu
      exact (mixed_all (fun x => (hu x).1) a ha).elim
    · exact fun _ hx _ => (hx.2 a ha).elim
    exact fun hu => ((hu (fun _ => false)).1.2 a ha).elim
  refine ⟨_,_,0,losses f g,proj false,proj true,Fee.zero_single ?_,Fee.add_wire ?_ ?_,by omega⟩
  · rintro x ⟨u,hu,hx⟩
    rcases hu with rfl | hu
    · rcases change_parent hx.1 with h | h
      · exact ⟨f,hf,change_mixed (fun hv => hl (.inl hv)) h⟩
      exact ⟨g,hg,change_mixed (fun hv => hl (.inr hv)) h⟩
    exact ⟨u,hu,hx⟩
  · exact fun _ hx hu => strong_new hx (fun h => hu ⟨f,hf,h⟩) (fun h => hu ⟨g,hg,h⟩)
  intro hu
  rw [losses_strong_all (fun x => (hu x).1) (fun x h => (hu x).2 ⟨f,hf,h⟩)
    (fun x h => (hu x).2 ⟨g,hg,h⟩)]
  decide

end QGCT.Gap.Slices.Branch
