module

public import QGCT.Cycles.SatOrientationGuard

/-!
# Two complementary singleton rows at every sufficiently large input length
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Orientation

open Cslib.Logic.PL
variable {A B D : Description} {R : List Bool → Bool}

open QGCT.Catalog.Split (Singletons atom atom_length concat)
open Anchor (bits bits_word incidence)

def uniform (a b : ℕ) (c : Bool) : CNF ℕ :=
  [(0,c) :: List.replicate a (0,c)] ++ List.replicate b [(0,c)]

theorem uniform_single (a b : ℕ) (c : Bool) : Singletons (uniform a b c) := by
  intro l hl x hx y hy
  simp only [uniform,List.mem_append,List.mem_singleton,List.mem_replicate] at hl
  rcases hl with rfl|⟨_,rfl⟩
  · simp [List.mem_replicate] at hx hy
    aesop
  simp only [List.mem_singleton] at hx hy
  exact hx.trans hy.symm

theorem replicate_length (b : ℕ) (c : Bool) :
    (encCNF (List.replicate b [(0,c)])).length = 11*b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [show List.replicate (b+1) [(0,c)] = atom 0 c ++ List.replicate b [(0,c)] from
      List.replicate_succ,concat,List.length_append,atom_length,ih]
    have hz : (encNat 0).length = 0 := rfl
    omega

theorem uniform_length (a b : ℕ) (c : Bool) :
    (encCNF (uniform a b c)).length = 11+10*a+11*b := by
  rw [uniform,concat,List.length_append,replicate_length]
  have hh : (encCNF [(0,c) :: List.replicate a (0,c)]).length = 11+10*a := by
    simp [encCNF]
    omega
  rw [hh]

theorem uniform_eval (a b : ℕ) (c : Bool) (τ : ℕ → Bool) :
    (uniform a b c).eval τ = true ↔ τ 0 = c := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h
    obtain ⟨l,hl,ht⟩ := (Clause.eval_eq_true_iff ..).mp
      (h _ (show (0,c) :: List.replicate a (0,c) ∈ uniform a b c from List.mem_cons_self ..))
    have he := uniform_single a b c _ (List.mem_cons_self ..) _ hl _ (List.mem_cons_self ..)
    subst l
    exact ht
  intro h l hl
  apply (Clause.eval_eq_true_iff ..).mpr
  refine ⟨(0,c),?_,h⟩
  simp only [uniform,List.mem_append,List.mem_singleton,List.mem_replicate] at hl
  rcases hl with rfl|⟨_,rfl⟩ <;> exact List.mem_cons_self ..

theorem uniform_check (a b : ℕ) (c : Bool) (w : List Bool) :
    sat.check (encCNF (uniform a b c),w) = true ↔ w.getD 0 false = c := by
  rw [sat_check,cnfDecoder.decode_enc,SAT.verifier]
  exact uniform_eval ..

theorem parameters (hn : 100 < n) : ∃ a b, 11+10*a+11*b = n :=
  ⟨(n-11)/10 - (n-11)%10,(n-11)%10,by omega⟩

def SingletonRows (D : Description) :=
  ∀ x, Singletons (cnfDecoder.decode x) → ∀ w, D.check (x,w) = sat.check (x,w)

theorem unit_rows (hR : Legal R) (b : ℕ) : SingletonRows (preserve hR b) :=
  fun _ hx => preserve_single hR b hx

theorem two_rows (h : SingletonRows D) (hn : 100 < n) :
    ∃ x : Bool → BitString n, ∀ c w,
      rows D n (x c) w = true ↔ (List.ofFn w).getD 0 false = c := by
  obtain ⟨a,b,he⟩ := parameters hn
  have hl (c) := (uniform_length a b c).trans he
  refine ⟨fun c => bits _ (hl c),fun c w => ?_⟩
  rw [rows,bits_word,h _ (by rw [cnfDecoder.decode_enc]; exact uniform_single a b c)]
  exact uniform_check ..

def space (K : Type*) [Field K] (D : Description) (n : ℕ) :=
  Submodule.span K (Set.range (incidence K D n).row)

theorem contains_one (K : Type*) [Field K] (h : SingletonRows D) (hn : 100 < n) :
    (fun _ => (1:K)) ∈ space K D n := by
  obtain ⟨x,hx⟩ := two_rows h hn
  have mem (c) : (incidence K D n).row (x c) ∈ space K D n :=
    Submodule.subset_span (Set.mem_range_self _)
  have he : (fun _ => (1:K)) =
      (incidence K D n).row (x true) + (incidence K D n).row (x false) := by
    funext w
    simp only [Pi.add_apply,Matrix.row_apply,incidence,Matrix.of_apply,hx]
    cases (List.ofFn w).getD 0 false <;> simp
  exact he ▸ (space K D n).add_mem (mem true) (mem false)

end Orientation

end PrefixGeometry

end QGCT.Cycles
