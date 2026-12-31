module

public import QGCT.Quantum.CounterEntropyBudget

/-!
# Joint information and changes remaining after entropy-bounded erasures
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.CounterEntropy

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Parity
open QGCT.Quantum.Nonlinear

variable {n m k t h d : ℕ} {x y : BitString n}

open scoped Classical

variable {J : Type} {P Q : (J → Bool) → Bool} {i j : J}
    {a a' : J → Bool} {b : Bool} {A B S : Finset J}

variable [Fintype J]

variable {f : BooleanFunction n} {T : Test f J} {C : Circuit signature n 1}

variable [NeZero n]

theorem residual (p : Pulse.Paired T) (hr : Function.Injective T.right)
    (hp : Across T A B) (hd : 2*d < A.card) (s : ℕ)
    (H : Finset (Fin (Counter.counter n s).size))
    (ha : Price (vector T (Counter.counter n s) H) h)
    (hb : Price (vector T (Counter.counter n s) (high T (Counter.counter n s) d \ H)) k) :
    B.card ≤ h+k := by
  apply priced (pair ha hb)
  intro x y e
  apply recover p hr hp hd s
  intro g hg
  by_cases he : g ∈ H
  · exact congrFun (congrArg Prod.fst e) ⟨g,he⟩
  exact congrFun (congrArg Prod.snd e) ⟨g,mem_sdiff.mpr ⟨hg,he⟩⟩

theorem residual_card (p : Pulse.Paired T) (hr : Function.Injective T.right)
    (hp : Across T A B) (hd : 2*d < A.card) (s : ℕ)
    (H : Finset (Fin (Counter.counter n s).size))
    (ha : EntropyAtMost (vector T (Counter.counter n s) H) h) :
    B.card ≤ h + (high T (Counter.counter n s) d \ H).card := by
  apply residual p hr hp hd s H ha.price
  exact Price.finite _ (by rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe])

omit [NeZero n] in
lemma high_charge (T : Test f J) (C : Circuit signature n 1) (d : ℕ) (H : Finset (Fin C.size)) :
    (high T C d \ H).card*(d*volume J) ≤ charge T C H := by
  rw [← smul_eq_mul,← sum_const]
  apply le_trans (sum_le_sum (f:=fun _ => d*volume J) (g:=fun t => weight (T.signal C t))
    fun _ e => (mem_filter.mp (mem_sdiff.mp e).1).2.le)
  exact sum_le_sum_of_subset fun g e => mem_sdiff.mpr
    ⟨(mem_filter.mp (mem_sdiff.mp e).1).1,(mem_sdiff.mp e).2⟩


end QGCT.Quantum.CounterEntropy
