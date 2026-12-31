module

public import QGCT.Consistency.TestLanguage
public import QGCT.Relay.Dichotomy

/-!
# One family of genuine polynomial programs meets both lower bounds

The benchmark rejects a satisfiable positive triple. It still
meets the full gate lower bound at every length, pays quadratic
sequential price on binary tests, satisfies all local identities
on those tests, and needs zero witness queries there. The use
of this one program separates the known necessary conditions
from the remaining universal goal.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Benchmark

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning QGCT.Consistency.Fragment Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}

open QGCT.Consistency.LocalBits

variable {F : Set Word} {tag : BitString r}


open Cslib.Complexity.UniformDiagonalization

def Bracket (F : Set Word) := baseline ⊆ F ∧ ∀ x, x ∈ F → x ∈ Prefix.sat.language

theorem lower : Bracket baseline := ⟨Set.Subset.rfl,sound⟩

theorem upper : Bracket Prefix.sat.language := ⟨fun _ => sound _,fun _ => id⟩

theorem Bracket.sandwich (H : Bracket F) : Sandwich F :=
  ⟨fun x hx => H.1 (Benchmark.sandwich.1 x hx),H.2⟩

theorem Bracket.calibrated (H : Bracket F) : Width.Calibrated F :=
  fun x hx => ⟨H.2 x,fun h => H.1 ((Benchmark.calibrated x hx).mpr h)⟩

theorem Bracket.marked (H : Bracket F) (tag : BitString r) (n : ℕ) :
    Tracks (accepts F) tag n := by
  intro x a hx hc
  apply Bool.eq_iff_iff.mpr
  rw [accepts_iff]
  refine ⟨fun h => (LocalBits.truth tag hc).mp (H.2 _ h),fun h => H.1 ?_⟩
  exact (accepts_iff _ _).mp ((Benchmark.marked tag n x a hx hc).trans h)

theorem Bracket.zero_queries (H : Bracket F) (n : ℕ) (E : Finset Word) :
    Messages.Tested (Stack.ask (accepts F)) n 0 E := by
  intro a
  refine ⟨Unit,inferInstance,Relay.emptyRun n (Stack.answer a),le_rfl,?_⟩
  intro x hx hn _ he
  have hv : x ∈ Prefix.sat.language ↔ Stack.answer a = true := by
    rw [← he]
    exact (H.calibrated x (fun _ hc => (hx.2 _ hc).2)).symm.trans (accepts_iff F x).symm
  let f (w : Word) := decide (w ∈ Prefix.sat.language)
  exact Relay.zero_query (f := f) (by intro w; simp [f]) n (Stack.answer a) x hn
    (Bool.eq_iff_iff.mpr ((by simp [f] : f x = true ↔ x ∈ Prefix.sat.language).trans hv))

theorem Bracket.adaptive (H : Bracket F) {b u t : ℕ} {L : Word → Word} {D : Word → Bool}
    (h : Stack.Adaptive n L b u t)
    (hf : ∀ x : Word, x.length = n → accepts F x = D (L x)) (hn : 315 ≤ n) :
    (n-283-16*u)^2 ≤ 32*t := by
  by_contra! hb
  obtain ⟨x,y,z,hc,_,hw⟩ := h.single hf hn hb
  have hfail := (conflict_iff (accepts F) x y z).mp hc
  have he : {w | accepts F w = true} = F := Set.ext (accepts_iff F)
  rw [he] at hfail
  exact detects.mp hfail.detect (H.calibrated.passes (fun _ h => ((hw x (by simp)).2 _ h).2))

theorem cofinal (j : ℕ) :
    ∃ i ≥ j, Bracket (Uniform.Search.base i) ∧
      pIndexed (i,encCNF positive) = false ∧ encCNF positive ∈ Prefix.sat.language ∧
      (∀ x, Width.Binary x → Local (Uniform.Search.base i) x) ∧
      (∀ n, 2*n+n/37-72 ≤ Centered.excess (Uniform.Search.base i) n) ∧
      (∀ n ≥ 315, (n-299)^2 ≤ 32*Catalog.Split.price (Uniform.Search.base i) n) ∧
      (∀ n, Messages.Tested (Stack.ask (fun x => pIndexed (i,x))) n 0 ∅) := by
  obtain ⟨i,hi,he⟩ := exists_setOf_pIndexed_eq baseline_poly j
  have he : Uniform.Search.base i = baseline := he
  have h : Bracket (Uniform.Search.base i) := he.symm ▸ lower
  have hu : (fun x => pIndexed (i,x)) = accepts (Uniform.Search.base i) :=
    funext fun x => Bool.eq_iff_iff.mpr (accepts_iff (Uniform.Search.base i) x).symm
  refine ⟨i,hi,h,Bool.eq_false_iff.mpr (fun hx => misses.2 (he ▸
    (show encCNF positive ∈ Uniform.Search.base i from hx))),misses.1,
    fun _ hx => h.calibrated.passes hx,?_,fun _ hn => h.calibrated.price hn,?_⟩
  · intro n
    exact (h.sandwich.gates n).trans_eq (Centered.excess_eq _ _).symm
  intro n
  rw [hu]
  exact h.zero_queries n ∅

end QGCT.Consistency.Benchmark
