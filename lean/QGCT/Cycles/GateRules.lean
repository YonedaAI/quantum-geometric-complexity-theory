module

public import QGCT.Cycles.Closure

/-!
# Complementary gate labels as independent checks

The branch bit is true when the corresponding vertex is claimed false.
A marked input prevents this claim. A hyperedge check asks either for a
true conclusion or at least one false premise. The final check asks for
a false output.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Closure

variable {V P : Type*}

open Checks

variable {C : Gates α V P} {b : V → Bool} {p : P}

def Gates.rules (C : Gates α V P) : Rules α V (Option P) where
  guard := C.marked
  accepts
    | none,v => if v=C.output then some true else none
    | some p,v => if v=C.head p then some false else
        if v∈C.premise p then some true else none

theorem Gates.output_pass :
    Pass C.rules b none ↔ b C.output=true := by
  constructor
  · rintro ⟨v,h⟩
    by_cases hv : v=C.output
    · simpa [rules,hv] using h.symm
    simp [rules,hv] at h
  exact fun h => ⟨C.output,by simp [rules,h]⟩

theorem Gates.edge_pass :
    Pass C.rules b (some p) ↔ b (C.head p)=false ∨ ∃ v∈C.premise p, b v=true := by
  constructor
  · rintro ⟨v,h⟩
    by_cases hv : v=C.head p
    · left;simpa [rules,hv] using h.symm
    by_cases hm : v∈C.premise p
    · exact .inr ⟨v,hm,by simpa [rules,hv,hm] using h.symm⟩
    simp [rules,hv,hm] at h
  rintro (h|⟨v,hm,h⟩)
  · exact ⟨C.head p,by simp [rules,h]⟩
  have hv : v≠C.head p := fun he => C.proper p (he ▸ hm)
  exact ⟨v,by simp [rules,hv,hm,h]⟩

theorem Gates.rules_iff : Feasible C.rules S ↔ ¬ C.accepts S := by
  rw [reject_iff]
  constructor
  · rintro ⟨b,hb,h⟩
    refine ⟨{v | b v=false},⟨?_,?_⟩,?_⟩
    · intro v a ha hm
      change b v=false
      cases he : b v with
      | false => rfl
      | true => exact (hb v he a ha hm).elim
    · intro p hp
      rcases edge_pass.mp (h (some p)) with he|⟨v,hv,he⟩
      · exact he
      exact (Bool.false_ne_true ((show b v=false from hp hv).symm.trans he)).elim
    intro he
    exact Bool.false_ne_true ((show b C.output=false from he).symm.trans
      (output_pass.mp (h none)))
  rintro ⟨A,ha,hn⟩
  refine ⟨fun v => decide (v∉A),?_,?_⟩
  · intro v hv a h hm
    exact of_decide_eq_true hv (ha.1 v a h hm)
  rintro (_|p)
  · exact output_pass.mpr (by simpa)
  apply edge_pass.mpr
  by_cases h : C.head p∈A
  · exact .inl (by simp [h])
  right
  by_contra! hh
  apply h
  exact ha.2 p fun v hv => of_not_not fun hn => (hh v hv) (decide_eq_true hn)

theorem Gates.fallback (C : Gates α V P) (S : Set α) :
    Allowed C.rules S (fun _ => false) ∧
      ∀ q, q≠none → Pass C.rules (fun _ => false) q := by
  refine ⟨fun _ h => (Bool.false_ne_true h).elim,?_⟩
  rintro (_|p) h
  · exact (h rfl).elim
  exact edge_pass.mpr (.inl rfl)

end Closure

end Switching

end QGCT.Cycles
