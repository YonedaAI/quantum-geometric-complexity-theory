module

public import QGCT.Cycles.Checks

/-!
# Classes at the fork, merge and gate tests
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

theorem junction_into_branch (h : (junction R c).tag S x=(junction R c).tag S (branch v e)) :
    ∃ t, x=branch v t := by
  have hh := congrArg Prod.fst h
  rcases x with ⟨w,t⟩|⟨q,d,t⟩
  · change branch (Q:=Q) w false=branch v false at hh
    rw [(branch_eq.mp hh).1]
    exact ⟨t,rfl⟩
  exact (port_ne (show port q (if t=c then none else d) t=branch v false from hh)).elim

theorem junction_into_port (h : (junction R c).tag S x=(junction R c).tag S (port q d t)) :
    ∃ d', x=port q d' t ∧ (t≠c → d'=d) := by
  have hh := congrArg Prod.fst h
  rcases x with ⟨v,e⟩|⟨r,d',t'⟩
  · exact (branch_ne (show branch v false=port q (if t=c then none else d) t from hh)).elim
  change port r (if t'=c then none else d') t'=port q (if t=c then none else d) t at hh
  obtain ⟨rfl,hd,rfl⟩ := port_eq.mp hh
  exact ⟨d',rfl,fun h' => by simpa [h'] using hd⟩

theorem junction_connect (d d' : Option V) :
    (junction R c).tag S (port q d c)=(junction R c).tag S (port q d' c) := by
  simp [junction,Stage.tag,port]

theorem junction_open :
    (junction R true).tag S (branch v e)=(junction R true).tag S (branch v t) := by
  simp [junction,Stage.tag,branch]

theorem junction_guard :
    (junction R false).tag S (branch v false)=(junction R false).tag S (branch v true) ↔
      ∀ a∈S, a∉R.guard v := by
  simp [junction,Stage.tag,branch,funext_iff]

theorem junction_allowed (h : Allowed R S b) (v : V) :
    (junction R false).tag S (branch v false)=(junction R false).tag S (branch v (b v)) := by
  cases he : b v with
  | false => rfl
  | true => exact junction_guard.mpr (h v he)

theorem tap_into_branch (h : (tap R q c).tag S x=(tap R q c).tag S (branch v e)) :
    x=branch v e ∨ x=port q (some v) c ∧ R.accepts q v=some (!e) := by
  have hh := congrArg Prod.fst h
  rcases x with p|⟨r,d,t⟩
  · exact .inl hh
  change (tap R q c).key (Sum.inr (r,d,t))=branch v e at hh
  simp only [tap] at hh
  split at hh
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    cases d with
    | none => exact (port_ne hh).elim
    | some w =>
      cases hw : R.accepts r w with
      | none => simp [hw] at hh
      | some b =>
        simp only [hw,branch_eq] at hh
        obtain ⟨rfl,rfl⟩ := hh
        exact .inr ⟨rfl,by simp [hw]⟩
  exact (port_ne hh).elim

theorem tap_port_key {y : Rail V Q} (h : (tap R q c).key y=port r d t) : y=port r d t := by
  rcases y with p|⟨r',d',t'⟩
  · simp [tap,port] at h
  simp only [tap] at h
  split at h
  · cases d' with
    | none => exact h
    | some w =>
      cases hw : R.accepts q w with
      | none => simp only [hw] at h;exact h
      | some b => simp [hw] at h
  exact h

theorem tap_still (h : r≠q ∨ t≠c ∨ d=none ∨ ∃ v, d=some v ∧ R.accepts q v=none)
    (he : (tap R q c).tag S x=(tap R q c).tag S (port r d t)) : x=port r d t := by
  apply tap_port_key (R:=R) (q:=q) (c:=c)
  refine (congrArg Prod.fst he).trans ?_
  change (tap R q c).key (Sum.inr (r,d,t))=port r d t
  rcases h with h|h|h|⟨v,rfl,h⟩ <;> simp [tap,h]

theorem tap_active (h : R.accepts q v=some e) :
    (tap R q c).tag S (port q (some v) c)=(tap R q c).tag S (branch v (!e)) := by
  simp [tap,Stage.tag,port,branch,h]

end Checks

end Switching

end QGCT.Cycles
