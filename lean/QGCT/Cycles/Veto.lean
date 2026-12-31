module

public import QGCT.Cycles.GateNormal

/-!
# Simultaneous veto by a shared system of monotone gates

For each hidden Boolean choice force one of two designated vertices.
The output must hold for every assignment of these choices. A rejecting
assignment exists exactly when a closed set omits the output but contains
at least one vertex in every pair. The pairs may overlap.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Veto

open Closure Checks Marking
variable {V P H : Type*}

variable {C : Gates α V P} {Z : H → Bool → V} {y : H → Bool}
  {A : Set V} {b : V → Bool}

def forced (C : Gates α V P) (Z : H → Bool → V) (S : Set α) (y : H → Bool) : Set V :=
  {v | ∀ A, C.Closed S A → (∀ h, Z h (y h)∈A) → v∈A}

def universal (C : Gates α V P) (Z : H → Bool → V) (S : Set α) :=
  ∀ y, C.output∈forced C Z S y

def Covers (Z : H → Bool → V) (A : Set V) :=
  ∀ i, ∃ c, Z i c∈A

theorem forced_choice (C : Gates α V P) (Z : H → Bool → V) (S : Set α) (y : H → Bool)
    (i : H) : Z i (y i)∈forced C Z S y := fun _ _ h => h i

theorem forced_closed (C : Gates α V P) (Z : H → Bool → V) (S : Set α) (y : H → Bool) :
    C.Closed S (forced C Z S y) := by
  refine ⟨fun v a ha h A hc _ => hc.1 v a ha h,fun p hp A hc hz => ?_⟩
  exact hc.2 p (fun v hv => hp hv A hc hz)

theorem rejects_iff :
    ¬ universal C Z S ↔ ∃ A, C.Closed S A ∧ Covers Z A ∧ C.output∉A := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := not_forall.mp h
    exact ⟨forced C Z S y,forced_closed C Z S y,
      fun i => ⟨y i,forced_choice C Z S y i⟩,hy⟩
  rintro ⟨A,ha,hc,hn⟩ h
  choose y hy using hc
  exact hn (h y A ha hy)

theorem monotone (C : Gates α V P) (Z : H → Bool → V) :
    Monotone (universal C Z) := by
  intro S T hst h y A ha hz
  exact h y A ⟨fun v a hs => ha.1 v a (hst hs),ha.2⟩ hz

def rules (C : Gates α V P) (Z : H → Bool → V) : Rules α V (Option (P ⊕ H)) where
  guard := C.marked
  accepts
    | none,v => C.rules.accepts none v
    | some (.inl p),v => C.rules.accepts (some p) v
    | some (.inr i),v => if ∃ c, Z i c=v then some false else none

theorem choice_pass (i : H) :
    Pass (rules C Z) b (some (.inr i)) ↔ ∃ c, b (Z i c)=false := by
  constructor
  · rintro ⟨v,hv⟩
    change (if ∃ c, Z i c=v then some false else none)=some (b v) at hv
    split at hv
    · rename_i h
      obtain ⟨c,rfl⟩ := h
      exact ⟨c,(Option.some.inj hv).symm⟩
    contradiction
  rintro ⟨c,hc⟩
  exact ⟨Z i c,by cases c <;> simp [rules,hc]⟩

theorem rules_iff : Feasible (rules C Z) S ↔ ¬ universal C Z S := by
  rw [rejects_iff]
  constructor
  · rintro ⟨b,hb,h⟩
    refine ⟨{v | b v=false},⟨?_,?_⟩,fun i => (choice_pass i).mp (h _),?_⟩
    · intro v a ha hm
      change b v=false
      cases he : b v with
      | false => rfl
      | true => exact (hb v he a ha hm).elim
    · intro p hp
      rcases (Gates.edge_pass (C:=C) (b:=b) (p:=p)).mp (h (some (.inl p))) with he|⟨v,hv,he⟩
      · exact he
      exact (Bool.false_ne_true ((show b v=false from hp hv).symm.trans he)).elim
    intro he
    exact Bool.false_ne_true ((show b C.output=false from he).symm.trans
      ((Gates.output_pass (C:=C) (b:=b)).mp (h none)))
  rintro ⟨A,ha,hc,hn⟩
  let b := fun v => decide (v∉A)
  refine ⟨b,?_,?_⟩
  · intro v hv a h hm
    exact of_decide_eq_true hv (ha.1 v a h hm)
  rintro (_|p|i)
  · exact (Gates.output_pass (C:=C) (b:=b)).mpr (by simp [b,hn])
  · apply (Gates.edge_pass (C:=C) (b:=b) (p:=p)).mpr
    by_cases h : C.head p∈A
    · exact .inl (by simp [b,h])
    right
    by_contra! hh
    apply h
    exact ha.2 p fun v hv => of_not_not fun hn => (hh v hv) (decide_eq_true hn)
  obtain ⟨c,he⟩ := hc i
  exact (choice_pass i).mpr ⟨c,by simp [b,he]⟩

theorem fallback (C : Gates α V P) (Z : H → Bool → V) (S : Set α) :
    Allowed (rules C Z) S (fun _ => false) ∧
      ∀ q, q≠none → Pass (rules C Z) (fun _ => false) q := by
  refine ⟨(C.fallback S).1,?_⟩
  rintro (_|p|i) h
  · exact (h rfl).elim
  · exact (C.fallback S).2 (some p) (by simp)
  exact (choice_pass i).mpr ⟨false,rfl⟩

end Veto

end Switching

end QGCT.Cycles
