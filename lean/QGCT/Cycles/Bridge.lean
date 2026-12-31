module

public import QGCT.Cycles.Route

/-!
# A private track tests one designated route
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

def Stage.withExtra (g : Stage α X) : Stage α (Option X) where
  key := Option.map g.key
  bit a x := (x.map (g.bit a)).getD false

def connector (t : X) : Stage α (Option X) where
  key x := some (x.getD t)
  bit _ _ := false

def exchange (s : X) : Equiv.Perm (Option X) := Equiv.swap none (some s)

@[simp] theorem exchange_none (s : X) : exchange s none=some s := Equiv.swap_apply_left _ _
@[simp] theorem exchange_some (s : X) : exchange s (some s)=none := Equiv.swap_apply_right _ _

theorem exchange_other {s x : X} (h : x≠s) : exchange s (some x)=some x := by
  simp [exchange,Equiv.swap_apply_def,h]

theorem exchange_involutive (s : X) : Function.Involutive (exchange s) := by
  intro x
  exact Equiv.swap_apply_self _ _ _

def bridge (D : Network α X) (t : X) : Network α (Option X) :=
  D.map Stage.withExtra ++ [connector t] ++ (D.map Stage.withExtra).reverse

@[simp] theorem bridge_length (D : Network α X) (t : X) :
    (bridge D t).length=2*D.length+1 := by simp [bridge];omega

variable {D : Network α X} {s t : X}

theorem Flow.withExtra {u v : Equiv.Perm X} (h : Flow S D u v) :
    Flow S (D.map Stage.withExtra) u.optionCongr v.optionCongr := by
  induction D generalizing u with
  | nil => exact congrArg Equiv.optionCongr (show u=v from h)
  | cons g D ih =>
    obtain ⟨a,ha,hd⟩ := h
    refine ⟨a.optionCongr,?_,ih hd⟩
    rintro (_ | x)
    · rfl
    exact congrArg (fun z => (some z.1,z.2)) (ha x)

theorem bridge_route (h : t∈reach S D {s}) : Flow S (bridge D t) 1 (exchange s) := by
  obtain ⟨v,hv,he⟩ := route_of_reach h
  have hh : Flow S (D.map Stage.withExtra) 1 v.optionCongr := by
    have hi : (1 : Equiv.Perm X).optionCongr=1 := by ext (_ | _) <;> rfl
    simpa only [hi] using hv.withExtra
  have hc : Flow S [connector t] v.optionCongr (v.optionCongr * exchange s) := by
    apply Flow.single
    rintro (_ | x)
    · rw [Equiv.Perm.mul_apply,exchange_none,← he]
      rfl
    by_cases hx : x=s
    · subst x
      rw [Equiv.Perm.mul_apply,exchange_some,← he]
      rfl
    rw [Equiv.Perm.mul_apply,exchange_other hx]
  have hr := hh.reverse.change_inputs (exchange s)
  rw [one_mul] at hr
  exact (hh.append hc).append hr

theorem spread_extra (g : Stage α X) (S : Set α) (R : Set X) :
    g.withExtra.spread S (some '' R) = some '' (g.spread S R) := by
  ext y
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
    cases y with
    | none => exact False.elim (Option.some_ne_none _ (show some (g.key x) = none from congrArg Prod.fst he))
    | some y =>
      have bits := congrArg Prod.snd he
      have hn : g.tag S x=g.tag S y := Prod.ext
        (Option.some.inj (show some (g.key x)=some (g.key y) from congrArg Prod.fst he))
        bits
      exact ⟨y,⟨x,hx,hn⟩,rfl⟩
  rintro ⟨y,⟨x,hx,he⟩,rfl⟩
  exact ⟨some x,⟨x,hx,rfl⟩,congrArg (fun z => (some z.1,z.2)) he⟩

theorem reach_extra (D : Network α X) (S : Set α) (R : Set X) :
    reach S (D.map Stage.withExtra) (some '' R) = some '' (reach S D R) := by
  induction D generalizing R with
  | nil => rfl
  | cons g D ih => rw [List.map_cons,reach_cons,spread_extra,ih,reach_cons]

theorem bridge_obstruction (h : t∉reach S D {s}) :
    none∉reach S (bridge D t) {some s} := by
  let R := reach S D {s}
  have he : (connector t).spread S (some '' R)=some '' R := by
    apply Set.Subset.antisymm _ ((connector t).stationary _ _)
    rintro y ⟨_,⟨x,hx,rfl⟩,he⟩
    have ht : x = y.getD t :=
      Option.some.inj (show some x = some (y.getD t) from congrArg Prod.fst he)
    cases y with
    | none =>
      change x=t at ht
      exact False.elim (h (ht ▸ hx))
    | some y => exact ⟨x,hx,congrArg some ht⟩
  rw [bridge,reach_append,reach_append,← Set.image_singleton,reach_extra,
    reach_cons,reach_nil,he,← List.map_reverse,reach_extra]
  simp


end Switching

end QGCT.Cycles
