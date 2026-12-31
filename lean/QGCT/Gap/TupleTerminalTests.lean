module

public import QGCT.Gap.TupleTerminalCoverage

/-!
# A finite family of tests at one helper

Close the inputs, then close the result of every immediately
available gate separately. If one helper never suffices all
these pools miss the demand. Every gate respects at least
one test since only gates enabled at the initial closed pool
can violate that test.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Terminal

variable {E U V W : Pool n} {x y z : BooleanFunction n} {a c : ℕ}
  {A B C : Multiset (Pool n)} {o : Op} {v : Fin (signature.Arity o) → BooleanFunction n}


abbrev GateAt (S : Pool n) := Σ o : Op, Fin (signature.Arity o) → ↥S

def result (u : GateAt S) := applyGate u.1 fun i => (u.2 i).val

theorem feasible_gate (S : Pool n) : Nonempty (GateAt S) :=
  ⟨⟨.const false,fun i => Fin.elim0 i⟩⟩

theorem cardinal (S : Pool n) :
    Fintype.card (GateAt S) ≤ 5*(S.ncard+1)^2 := by
  have ho : Fintype.card Op = 5 := by decide
  unfold GateAt
  rw [Fintype.card_sigma]
  have hu (o : Op) : Fintype.card (Fin (signature.Arity o) → ↥S) ≤ (S.ncard+1)^2 := by
    rw [Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (by omega) (Probe.arity_two o))
  simpa [ho] using sum_le_sum (s:=univ) (fun o _ => hu o)

theorem branch (hi : Closed E S) (h : Reached E S 0) (u : GateAt S) :
    ∃ T, Closed E T ∧ Reached E T 1 ∧ result u ∈ T := by
  have hv (i) : (u.2 i).val ∈ S := (u.2 i).property
  obtain ⟨T,ht,hr,hh,_⟩ := (h.extra (o:=u.1) hv).close
    (hi.1.trans (Set.subset_insert _ _))
  exact ⟨T,ht,hr,hh (Set.mem_insert _ _)⟩

theorem tests (he : Disjoint E (inputs n)) (hh : E.ncard+1 < poolCost E)
    (hS : Closed E S) (hs : Reached E S 0) :
    ∃ Z : Option (GateAt S) → Pool n, (∀ i, Closed E (Z i)) ∧
      (∀ i, ¬ E ⊆ Z i) ∧ Bounded Z (Fintype.card (GateAt S)) := by
  choose T ht hr hx using branch hS hs
  let Z := fun i : Option (GateAt S) => i.elim S T
  refine ⟨Z,?_,?_,?_⟩
  · intro i
    cases i with
    | none => exact hS
    | some u => exact ht u
  · intro i h
    cases i with
    | none =>
      have := hs.finish he h
      omega
    | some u =>
      have := (hr u).finish he h
      omega
  have h (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n) :
      ∃ i, (∀ j, v j ∈ Z i) → applyGate o v ∈ Z i := by
    by_cases hv : ∀ j, v j ∈ S
    · let u : GateAt S := ⟨o,fun j => ⟨v j,hv j⟩⟩
      exact ⟨some u,fun _ => hx u⟩
    exact ⟨none,fun h => (hv h).elim⟩
  simpa using gate_bound h

def budget (E : Pool n) := 5*(E.ncard+n+1)^2

theorem two_units (he : Disjoint E (inputs n)) (hh : E.ncard+1 < poolCost E) :
    ∃ b, 0 < b ∧ b ≤ budget E ∧
      ∃ p : SubmodPrice n b, b*(E.ncard+1)+1 ≤ p.value E := by
  obtain ⟨S,hS,hs,hc⟩ := initial E
  obtain ⟨Z,hz,ht,hb⟩ := tests he hh hS hs
  have hi := feasible_gate S
  have hu := (cardinal S).trans (Nat.mul_le_mul_left 5
    (Nat.pow_le_pow_left (Nat.add_le_add_right hc 1) 2))
  obtain ⟨p,hp⟩ := obstructs he hz hb ht
  rw [Fintype.card_option] at hp
  refine ⟨_,Fintype.card_pos,hu,p,?_⟩
  rw [mul_add,mul_one]
  omega

theorem one_unit (he : Disjoint E (inputs n)) (hh : E.ncard < poolCost E) :
    ∃ p : SubmodPrice n 1, E.ncard+1 ≤ p.value E := by
  obtain ⟨S,hS,hs,_⟩ := initial E
  have hn : ¬ E ⊆ S := by
    intro h
    have := hs.finish he h
    omega
  let Z := fun _ : Unit => S
  have hb : Bounded Z 1 := by
    intro o v
    simpa using card_le_univ (violations Z o v)
  obtain ⟨p,hp⟩ := obstructs he (fun _ => hS) hb (fun _ => hn)
  exact ⟨p,by simpa [add_comm] using hp⟩

end Terminal

end QGCT.Gap.Tuple