module

public import QGCT.Cycles.Switch

/-!
# Extending a single temporal path to a sequence of permutations
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

/-- The permutation records the current track of each initial input. -/
def Flow (S : Set α) : Network α X → Equiv.Perm X → Equiv.Perm X → Prop
  | [],u,v => u=v
  | g::D,u,v => ∃ w : Equiv.Perm X, (∀ x, g.tag S (u x)=g.tag S (w x)) ∧ Flow S D w v

variable {D E : Network α X} {u v w : Equiv.Perm X}

theorem Flow.single {g : Stage α X} (he : ∀ x, g.tag S (u x)=g.tag S (v x)) :
    Flow S [g] u v := ⟨v,he,rfl⟩

theorem Flow.append (h : Flow S D u v) (h' : Flow S E v w) : Flow S (D++E) u w := by
  induction D generalizing u with
  | nil => rw [Flow] at h;subst u;exact h'
  | cons g D ih =>
    obtain ⟨a,ha,hd⟩ := h
    exact ⟨a,ha,ih hd⟩

theorem Flow.reverse (h : Flow S D u v) : Flow S D.reverse v u := by
  induction D generalizing u with
  | nil => exact (show u=v from h).symm
  | cons g D ih =>
    obtain ⟨a,ha,hd⟩ := h
    rw [List.reverse_cons]
    exact (ih hd).append (Flow.single (fun x => (ha x).symm))

theorem Flow.change_inputs (h : Flow S D u v) (w : Equiv.Perm X) :
    Flow S D (u*w) (v*w) := by
  induction D generalizing u with
  | nil => exact congrArg (·*w) (show u=v from h)
  | cons g D ih =>
    obtain ⟨a,ha,hd⟩ := h
    exact ⟨a*w,fun x => ha (w x),ih hd⟩

theorem Flow.schedule (h : Flow S D u v) :
    ∃ z : ℕ → Equiv.Perm X, z 0=u ∧ z D.length=v ∧
      ∀ k<D.length, ∀ x, (layer D (k+1)).tag S (z k x) =
        (layer D (k+1)).tag S (z (k+1) x) := by
  induction D generalizing u with
  | nil => exact ⟨fun _ => u,rfl,h,fun k hk => by simp at hk⟩
  | cons g D ih =>
    obtain ⟨a,ha,hd⟩ := h
    obtain ⟨z,hz,he,hs⟩ := ih hd
    let Z : ℕ → Equiv.Perm X := fun
      | 0 => u
      | k+1 => z k
    refine ⟨Z,rfl,he,?_⟩
    rintro (_ | k) hk x
    · change g.tag S (u x)=g.tag S (z 0 x)
      rw [hz,ha]
    exact hs k (Nat.lt_of_succ_lt_succ hk) x

theorem route_of_reach {s t : X} (h : t∈reach S D {s}) :
    ∃ v : Equiv.Perm X, Flow S D 1 v ∧ v s=t := by
  induction D using List.reverseRecOn generalizing t with
  | nil => exact ⟨1,rfl,(show t=s from h).symm⟩
  | append_singleton D g ih =>
    rw [reach_append] at h
    obtain ⟨a,ha,he⟩ := h
    obtain ⟨v,hv,hs⟩ := ih ha
    let τ := Equiv.swap a t
    have hh (x) : g.tag S (v x)=g.tag S ((τ*v) x) := by
      simp only [τ,Equiv.Perm.mul_apply,Equiv.swap_apply_def]
      split_ifs with hx hy
      · rw [hx,he]
      · rw [hy,he]
      rfl
    exact ⟨τ*v,hv.append (Flow.single hh),by simp [hs,τ]⟩


end Switching

end QGCT.Cycles
