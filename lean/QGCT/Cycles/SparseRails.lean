module

public import QGCT.Cycles.ProjectSignals
public import QGCT.Cycles.CheckPrice

/-!
# Only actual variable occurrences require candidate ports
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

def retained (R : Rules α V Q) : Rail V Q → Prop
  | .inl _ => True
  | .inr (_,none,_) => True
  | .inr (q,some v,_) => R.accepts q v≠none

abbrev Used (R : Rules α V Q) := Subtype (retained R)

def AllowedPorts (R : Rules α V Q) (f : Q → Option V) :=
  ∀ q e, retained R (port q (f q) e)

def place (R : Rules α V Q) (b : V → Bool) (f : Q → Option V)
    (h : AllowedPorts R f) (p : Q → Bool) (i : Wire V Q) : Used R :=
  ⟨state b f p i,by cases i with
    | inl => trivial
    | inr q => exact h q _⟩

def start (R : Rules α V Q) : Wire V Q → Used R :=
  place R (fun _ => false) (fun _ => none) (fun _ _ => trivial) (fun _ => false)

def stop (R : Rules α V Q) : Wire V Q → Used R :=
  place R (fun _ => false) (fun _ => none) (fun _ _ => trivial) (fun _ => true)

theorem place_injective {f : Q → Option V} (h : AllowedPorts R f) (p : Q → Bool) :
    Function.Injective (place R b f h p) :=
  fun _ _ he => state_injective _ _ _ (congrArg Subtype.val he)

def sparseTwist (R : Rules α V Q) : Equiv.Perm (Used R) :=
  twist.subtypePerm (p:=retained R) <| by
    rintro (x|⟨q,_|v,c⟩) <;> exact Iff.rfl

theorem sparseTwist_start (R : Rules α V Q) (i : Wire V Q) :
    (sparseTwist R).symm (start R i)=stop R i := Subtype.ext (twist_entry i)

theorem tap_retained {y : Rail V Q}
    (he : (tap R q c).tag S x=(tap R q c).tag S y) (hx : retained R x) :
    retained R y := by
  rcases y with z|⟨r,_|v,t⟩
  · trivial
  · trivial
  change R.accepts r v≠none
  intro hn
  have hs : r≠q ∨ t≠c ∨ some v=none ∨ ∃ w, some v=some w ∧ R.accepts q w=none := by
    by_cases hr : r=q
    · subst r
      exact .inr (.inr (.inr ⟨v,rfl,hn⟩))
    exact .inl hr
  have he' : x=port r (some v) t := tap_still hs he
  rw [he'] at hx
  exact hx hn

theorem body_respects (R : Rules α V Q) (S : Set α) (L : List Q) :
    Respects S (body R L) (retained R) := by
  intro g hg x y he
  obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl <;> exact ⟨tap_retained he,tap_retained he.symm⟩

def sparse [Fintype Q] (R : Rules α V Q) := (stages R (order Q)).map (project (retained R))

end Checks

end Switching

end QGCT.Cycles
