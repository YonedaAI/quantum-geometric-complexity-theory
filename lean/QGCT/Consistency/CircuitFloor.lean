module

public import QGCT.Consistency.Corners

/-!
# Near-doubling for the original SAT table and any relay bit

At every sufficiently large length, each pair of interior
coordinates realizes XOR or its complement. This forces at
least twice the input length minus 142 gates, also for an
arbitrary full-input bit allowing polynomially many witness
queries. The constant loss is independent of the query exponent.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Consistency.Frame

namespace Locks

variable {r h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {f : Word → Bool} {u v : BitString r} {i l : Name d}

namespace Window

variable {t : ℕ} {e : Bool}

open Cslib.Circuits Cslib.Circuits.Boolean Filter


theorem dichotomy (f : Word → Bool) (hm : 254+3*extent r ≤ m) :
    2*m-142 ≤ Centered.excess (Master.language f) m ∨ Large f m r := by
  by_cases h : Large f m r
  · exact Or.inr h
  left
  rw [show 2*m-142 = 2*(m-34-36)-2 by omega]
  apply interval
  intro i l hi hl hj
  obtain ⟨s⟩ := squares hm hi hl (by omega)
  exact s.reads h

theorem energy (ha : AssistedAt f m t) (h : Large f m r) : 2^r ≤ 72*t^2 := by
  obtain ⟨q,hq,⟨c⟩⟩ := h
  obtain ⟨Z,hZ,D,ht,hd⟩ := ha (f c.base)
  have := (c.energy D hd).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))
  omega

theorem forced_gates (hm : 254+3*extent r ≤ m)
    (ha : AssistedAt f m t) (ht : 72*t^2 < 2^r) :
    2*m-142 ≤ complexity interpretation (single ((Master.language f).slice m)) := by
  rw [←Centered.excess_eq]
  exact (dichotomy f hm).resolve_right fun h => ht.not_ge (energy ha h)

theorem exact_bit (m : ℕ) {L : Language Bool}
    (hf : ∀ x, x ∈ Prefix.sat.language ↔ f x = true) (he : L = Master.language f) :
    254 ≤ m → 2*m-142 ≤ Centered.excess L m := by
  intro hm
  have ha : AssistedAt f m 0 := fun b => ⟨Unit,inferInstance,Relay.emptyRun m b,
    le_rfl,Relay.zero_query hf m b⟩
  rw [he,Centered.excess_eq]
  exact forced_gates (r := 0) (by simpa [extent] using hm) ha (by decide)

theorem sat_gates (hm : 254 ≤ m) :
    2*m-142 ≤ complexity interpretation (single (Prefix.sat.language.slice m)) := by
  let g (w : Word) := decide (w ∈ Prefix.sat.language)
  have he : ∀ x, x ∈ Prefix.sat.language ↔ g x = true := by simp [g]
  rw [←Centered.excess_eq]
  exact exact_bit m he (Set.ext he) hm

theorem catalog_floor (hm : 254 ≤ m) :
    2*m-142 ≤ Centered.excess Prefix.sat.language m := by
  rw [Centered.excess_eq]
  exact sat_gates hm

theorem full (hm : 2304 ≤ m) (ha : AssistedAt f m t) :
    2*m-142 ≤ Centered.excess (Master.language f) m ∨ 2^(quota m-1) ≤ 36*t^2 := by
  rcases dichotomy (r := quota m) f (m := m) (by have := budget m; omega) with hh|hh
  · exact Or.inl hh
  right
  have h := energy ha hh
  have hr := (room hm).1
  rw [show quota m = (quota m-1)+1 by omega,pow_succ] at h
  omega

theorem required (ha : Relay.Assisted f d) :
    ∀ᶠ m in atTop, 2*m-142 ≤ Centered.excess (Master.language f) m := by
  filter_upwards [eventually_ge_atTop 2304,beyond_poly d] with m hm hh
  exact (full (t := (m+1)^d) hm (fun b => ha m b)).resolve_right hh.not_ge

end Window

end Locks

end QGCT.Consistency
