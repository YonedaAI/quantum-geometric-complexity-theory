module

public import QGCT.Cycles.SatFrame
public import QGCT.Cycles.SatRecognize

/-!
# Short certificates for the SAT support condition

Regardless of parser alignment, every forbidden input lies in a cylinder of
codimension at most ceiling(n/2) containing no accepting SAT witness.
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

namespace Frame

open Context

def tail (x : BitString (n+1)) : BitString n := fun i => x i.succ

def status (x : BitString n) := parse (List.ofFn x)

theorem status_cons (x : BitString (n+1)) : status x = add (x 0) (status (tail x)) := by
  unfold status
  rw [List.ofFn_succ]
  rfl

def fixes (S : Finset (Fin n)) (x y : BitString n) := ∀ j ∈ S, x j = y j

def shifted (S : Finset (Fin n)) := S.map (Fin.succEmb n)

theorem shifted_card (S : Finset (Fin n)) : (shifted S).card = S.card := card_map _

theorem shifted_iff (S : Finset (Fin n)) (x y : BitString (n+1)) :
    fixes (shifted S) x y ↔ fixes S (tail x) (tail y) := by
  simp only [fixes,shifted,Finset.forall_mem_map]
  rfl

theorem pins (x : BitString n) :
    ∃ S : Finset (Fin n), 2*S.card ≤ n + debt (status x) ∧
      ∀ y, fixes S x y → sub (status y) (status x) = true := by
  induction n with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    intro y _
    simp only [status,List.ofFn_zero]
    rfl
  | succ n ih =>
    obtain ⟨S,hc,hs⟩ := ih (tail x)
    have hd := debt_step (x 0) (status (tail x))
    cases hb : pinBit (x 0) (status (tail x))
    · refine ⟨shifted S, ?_, ?_⟩
      · rw [shifted_card,status_cons]
        rw [hb] at hd
        simp only [Bool.toNat_false] at hd
        omega
      intro y hy
      rw [status_cons,status_cons]
      exact force_step _ _ _ _ (hs _ ((shifted_iff _ _ _).mp hy)) (by simp [hb])
    refine ⟨insert 0 (shifted S), ?_, ?_⟩
    · have hi := card_insert_le 0 (shifted S)
      rw [shifted_card] at hi
      rw [hb] at hd
      simp only [Bool.toNat_true] at hd
      rw [status_cons]
      omega
    intro y hy
    rw [status_cons,status_cons]
    have ht : fixes (shifted S) x y := fun j hj => hy j (mem_insert_of_mem hj)
    exact force_step _ _ _ _ (hs _ ((shifted_iff _ _ _).mp ht))
      (fun _ => (hy 0 (mem_insert_self ..)).symm)

theorem starts (x : BitString (n+2)) :
    start (status x) = (x 0 && ready (status (tail (tail x)))) := by
  rw [status_cons, (transitions _ _).1,status_cons,(transitions _ _).2.1]

theorem obstruction (x : BitString n) (hx : start (status x) ≠ true) :
    ∃ S : Finset (Fin n), S.card ≤ (n+1)/2 ∧
      ∀ y, fixes S x y → start (status y) ≠ true := by
  by_cases h : n ≤ 1
  · exact ⟨univ, by simp; omega,fun y hy => (funext fun i => hy i (mem_univ i)) ▸ hx⟩
  match n with
  | 0 | 1 => omega
  | n+2 =>
    by_cases hb : x 0 = true
    · obtain ⟨S,hc,hs⟩ := pins (tail (tail x))
      have hd : debt (status (tail (tail x))) ≤ 3 := by
        cases status (tail (tail x)) <;> decide
      refine ⟨shifted (shifted S), by rw [shifted_card,shifted_card]; omega,?_⟩
      intro y hy he
      rw [starts, Bool.and_eq_true] at he
      rw [starts, hb, Bool.true_and] at hx
      rw [shifted_iff,shifted_iff] at hy
      exact hx (sub_ready _ _ (hs _ hy) he.2)
    refine ⟨{0},by rw [card_singleton]; omega,?_⟩
    intro y hy he
    rw [starts, Bool.and_eq_true] at he
    exact hb ((hy _ (mem_singleton_self _)).trans he.1)

def compares (f g : Predicate n r) (d : ℕ) :=
  ∀ S : Finset (Fin n), S.card ≤ d → matching f g S

theorem competitor {g : Predicate n n} (h : compares (rows sat n) g ((n+1)/2))
    (x w : BitString n) (hx : g x w = true) : start (status x) = true := by
  by_contra hn
  obtain ⟨S,hc,hs⟩ := obstruction x hn
  obtain ⟨π,hπ⟩ := (matching_iff _ _ _).mp (h S hc)
  obtain ⟨⟨y,v⟩,hy⟩ := π.surjective (x,w)
  have he := hπ (y,v)
  rw [hy] at he
  exact hs y (fun i hi => (he.2 i hi).symm) (supports_sat y v (he.1.trans hx))

end Frame

end PrefixGeometry

end QGCT.Cycles
