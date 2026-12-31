module

public import QGCT.Cycles.Junction
public import QGCT.Cycles.Detour

/-!
# Routing all gate checks certified by a branch assignment
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Checks

variable {V Q : Type*}
variable {R : Rules α V Q} {b : V → Bool} {q r : Q} {v : V} {c e t : Bool}
  {x : Rail V Q} {d : Option V}

variable [Fintype V] [Fintype Q] {H : Q → Prop} {f : Q → Option V} {L : List Q}

def active (H : Q → Prop) : Wire V Q → Prop
  | .inl _ => True
  | .inr q => H q

def pending (L : List Q) (q : Q) := decide (q∉L)

theorem take_branches (hb : Allowed R S b) :
    Carries S [junction R false] (active H) entry (state b f (fun _ => false)) := by
  apply Carries.single (state_injective _ _ _) (state_injective _ _ _)
  rintro (v|q) _
  · exact junction_allowed hb v
  exact junction_connect none (f q)

theorem join_branches :
    Carries S [junction R true] (active H) (state b f (fun _ => true)) exit := by
  apply Carries.single (state_injective _ _ _) (state_injective _ _ _)
  rintro (v|q) _
  · exact junction_open
  exact junction_connect (f q) none

def Chooses (R : Rules α V Q) (H : Q → Prop) (b : V → Bool) (f : Q → Option V) :=
  ∀ q, H q → ∃ v, f q=some v ∧ R.accepts q v=some (b v)

theorem check_route (hf : Chooses R H b f) (hq : q∉L) :
    Carries S [tap R q false,tap R q true] (active H)
      (state b f (pending (q::L))) (state b f (pending L)) := by
  apply Carries.detour (.inr q) (state_injective _ _ _) (state_injective _ _ _)
  · rintro (v|r) hr
    · rfl
    have hn : r≠q := fun h => hr (congrArg Sum.inr h)
    simp [state,pending,hn]
  intro h
  obtain ⟨v,he,hv⟩ := hf q h
  refine ⟨branch v (!(b v)),?_,?_,?_⟩
  · rintro (w|r) _
    · by_cases hw : w=v
      · simp [state,hw]
      simp [state,hw]
    exact port_ne
  · simpa [state,pending,he] using (tap_active (S:=S) (c:=false) hv)
  simpa [state,pending,hq,he] using (tap_active (S:=S) (c:=true) hv).symm

theorem body_route (hf : Chooses R H b f) (hL : L.Nodup) :
    Carries S (body R L) (active H)
      (state b f (pending L)) (state b f (fun _ => true)) := by
  induction L with
  | nil => exact Carries.refl _
  | cons q L ih =>
    rw [List.nodup_cons] at hL
    exact (check_route hf hL.1).append (ih hL.2)

theorem stages_route (hL : L.Nodup) (hc : ∀ q, q∈L) (hb : Allowed R S b)
    (hp : ∀ q, H q → Pass R b q) :
    Carries S (stages R L) (active H) entry exit := by
  have hw (q) : ∃ d : Option V, H q → ∃ v, d=some v ∧ R.accepts q v=some (b v) := by
    by_cases hq : H q
    · obtain ⟨v,hv⟩ := hp q hq
      exact ⟨some v,fun _ => ⟨v,rfl,hv⟩⟩
    exact ⟨none,fun h => (hq h).elim⟩
  choose f hf using hw
  have h := body_route (S:=S) (R:=R) (H:=H) (b:=b) (f:=f) hf hL
  rw [show pending L=(fun _ => false) from funext fun q => by simp [pending,hc q]] at h
  exact ((take_branches hb).append h).append join_branches

end Checks

end Switching

end QGCT.Cycles
