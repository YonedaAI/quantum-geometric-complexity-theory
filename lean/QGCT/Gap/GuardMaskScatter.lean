module

public import QGCT.Gap.GuardMaskJunction

/-!
# A split input order for the masked disjunction

Move the control coordinates to the front of the
base task. The two lowest layers of the enlarged
partial truth table force the entire binary penalty
of every seven-bit term.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Scatter

open BooleanSemantics Slices
open Slices.Lift (front rear)

variable {h : Wire n} {u : Wire (n+r)} {d N : ℕ}



def control (n r : ℕ) : (m : ℕ) → BitString (n+r+7*m) → BitString n
  | 0,x => front x
  | m+1,x => control n r m (right (next (n+r+7*m)) x)

def payload (n r : ℕ) : (m : ℕ) → BitString (n+r+7*m) → BitString (r+7*m)
  | 0,x => rear x
  | m+1,x =>
    let e := next (n+r+7*m)
    install (next (r+7*m)) (left e x) (payload n r m (right e x))

def combine (h : Wire n) (g : Wire r) (m : ℕ) : Wire (n+r+7*m) :=
  fun s => h (control n r m s) ^^ chain g m (payload n r m s)

theorem payload_step (g : Wire r) (m : ℕ) (x : BitString (n+r+7*(m+1))) :
    chain g (m+1) (payload n r (m+1) x) =
      (seven (left (next (n+r+7*m)) x) ||
        chain g m (payload n r m (right (next (n+r+7*m)) x))) := by
  simp [chain,joined,payload]

theorem zero (h : Wire n) (g : Wire r) (m : ℕ) {x : BitString (n+r+7*m)}
    (hx : x ∈ (expand (junction h g) m).zeros) :
    h (control n r m x) = false ∧ chain g m (payload n r m x) = false := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    rw [expand] at hx
    obtain ⟨ha,hb⟩ := hx
    rw [control,payload_step,ha]
    exact ih hb

theorem passes (h : Wire n) (g : Wire r) (m : ℕ) :
    Passes (expand (junction h g) m) (combine h g m) := by
  constructor
  · intro x hx
    obtain ⟨ha,hb⟩ := zero h g m hx
    simp [combine,ha,hb]
  intro x hx
  induction m with
  | zero =>
    rcases hx with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [combine,control,payload,chain,ha,hb]
  | succ m ih =>
    rw [expand] at hx
    change (_ ^^ chain g (m+1) (payload n r (m+1) x)) = true
    rw [payload_step]
    rcases hx with ⟨ha,hb⟩|⟨ha,hb⟩
    · have hh := (zero h g m hb).1
      simp [control,ha,hh]
    rw [ha]
    exact ih _ hb

theorem lower (hh : ¬Static h) (hg : ∃ x, g x = false) (m : ℕ) :
    poolCost {h} + (Support.support g).card + 11*m ≤ poolCost {combine h g m} :=
  Promise.lower (both hh hg) (passes _ _ _) (fun _ hu => partial_lower hu hh hg)

def Free (ρ : BitString n → BitString r) := ∀ i, ∃ j, ∀ x, ρ x i = x j

theorem control_free (n r m : ℕ) : Free (control n r m) := by
  induction m with
  | zero => exact fun i => ⟨i.castAdd r,fun _ => rfl⟩
  | succ m ih =>
    intro i
    obtain ⟨j,hj⟩ := ih i
    exact ⟨next (n+r+7*m) (.inr j),fun x => hj _⟩

theorem payload_free (n r m : ℕ) : Free (payload n r m) := by
  induction m with
  | zero => exact fun i => ⟨Fin.natAdd n i,fun _ => rfl⟩
  | succ m ih =>
    intro i
    obtain ⟨j,rfl⟩ := (next (r+7*m)).surjective i
    cases j with
    | inl j => exact ⟨next (n+r+7*m) (.inl j),fun x => by simp [payload,left]⟩
    | inr j =>
      obtain ⟨a,ha⟩ := ih j
      refine ⟨next (n+r+7*m) (.inr a),fun x => ?_⟩
      simp [payload,ha,right]

end Scatter


end QGCT.Gap.PairTests.Isolation.Guard
