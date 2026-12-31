module

public import QGCT.Gap.GuardMaskScatter

/-!
# A mask-count-independent loss in the ordinary bound

For every function g with a rejecting row, every m
and every d, XOR with d+1 independent bits after m
seven-bit disjunctions costs at least

    |support(g)| + 11m + 4d.

This bound complements the lower bound C(g)+11m+3(d+1).
It is strongest when the number of mask bits is large.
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



def weave (x : BitString r) : {n : ℕ} → BitString n → BitString (r+n)
  | 0,_ => x
  | _n+1,y => Fin.cons (y 0) (weave x (Fin.tail y))

theorem mask_weave (g : Wire r) (x : BitString r) (y : BitString n) :
    maskParity g n (weave x y) = (parity n y ^^ g x) := by
  induction n with
  | zero =>
    simp [maskParity,weave,parity,parityOn_eq_sum]
    cases g x <;> rfl
  | succ n ih =>
    have he : parity (n+1) y = (y 0 ^^ parity n (Fin.tail y)) := by
      simpa only [Fin.cons_self_tail] using Xor.parity_cons (y 0) (Fin.tail y)
    rw [maskParity_step,weave,he]
    simp [balancedLift,ih]

theorem weave_free {X : BitString k → BitString r} {Y : BitString k → BitString n}
    (hx : Free X) (hy : Free Y) : Free (fun s => weave (X s) (Y s)) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    have ht : Free (fun s => Fin.tail (Y s)) := fun i => hy i.succ
    intro j
    cases j using Fin.cases with
    | zero =>
      obtain ⟨a,ha⟩ := hy 0
      exact ⟨a,fun s => by simp [weave,ha]⟩
    | succ j =>
      obtain ⟨a,ha⟩ := ih ht j
      exact ⟨a,fun s => by simp only [weave,Fin.cons_succ]; exact ha s⟩

theorem Free.coordinates {X : BitString k → BitString r} (hX : Free X) :
    Voting.coordinates X ⊆ inputs k := by
  rintro _ ⟨i,rfl⟩
  obtain ⟨a,ha⟩ := hX i
  exact ⟨a,funext fun s => (ha s).symm⟩

theorem Free.batch {X : BitString k → BitString r} (hX : Free X) (g : Wire r) (N : ℕ) :
    batchCost {g ∘ X} N ≤ batchCost {g} N := Lift.batch_project _ hX.coordinates _ _

theorem Free.cost {X : BitString k → BitString r} (hX : Free X) (g : Wire r) :
    poolCost {g ∘ X} ≤ poolCost {g} := by
  simpa only [batchCost_one] using hX.batch g 1

theorem parity_live (d : ℕ) : ¬Static (parity (d+1)) := by
  rintro ⟨a,he⟩
  have hh := parity_update_not (ground (d+1)) 0
  rw [he] at hh
  cases a <;> contradiction

theorem masked (hg : ∃ x, g x = false) (m d : ℕ) :
    4*d + (Support.support g).card + 11*m ≤ poolCost {Xor.hard g m (d+1)} := by
  let X := fun x => weave (payload (d+1) r m x) (control (d+1) r m x)
  have hx : Free X := weave_free (payload_free _ _ _) (control_free _ _ _)
  have he : Xor.hard g m (d+1) ∘ X = combine (parity (d+1)) g m :=
    funext fun _ => mask_weave _ _ _
  have h := lower (parity_live d) hg m
  rw [Lift.cost_single,Full.parity_exact (Nat.succ_pos d),← he] at h
  exact h.trans (hx.cost _)

theorem combined (hg : ¬Static g) (m d : ℕ) :
    11*m + max (poolCost {g} + 3*(d+1)) ((Support.support g).card + 4*d) ≤
      poolCost {Xor.hard g m (d+1)} := by
  have := (Xor.hard_cost hg m (d+1)).1
  have := masked (nonstatic_values hg false) m d
  omega

end Scatter


end QGCT.Gap.PairTests.Isolation.Guard
