module

public import QGCT.Cycles.SatCloudLong

/-!
# Testing a raw prefix on all short assignments

Every assignment to every address below 2^a is probed using the same
length. A prefix marked by the low-density label on the common
probe can survive only a bounded fraction of these tests.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

def nameBudget (a : ℕ) := (8*a+11)*2^a + 23

theorem range_cost (a : ℕ) : cost (List.range (2^a)) + 23 ≤ nameBudget a := by
  have he : ((List.range (2^a)).map Nat.size).sum ≤
      ((List.range (2^a)).map (fun _ => a)).sum :=
    List.sum_le_sum (fun _ hv => Nat.size_le.mpr (List.mem_range.mp hv))
  simp only [List.map_const',List.sum_replicate,List.length_range,smul_eq_mul] at he
  unfold cost nameBudget
  rw [List.length_range]
  nlinarith only [he]

def signs {a : ℕ} (z : BitString (2^a)) := fun v : ℕ =>
  if h : v < 2^a then z ⟨v,h⟩ else false

def test {a : ℕ} (m : ℕ) (z : BitString (2^a)) :=
  reset ++ (encCNF (lock (signs z) (List.range (2^a))) ++
    tailWord (m - (cost (List.range (2^a)) + 23)))

variable {a : ℕ} {z : BitString (2^a)}

theorem test_length (hm : nameBudget a ≤ m) (z : BitString (2^a)) :
    (test m z).length = m := by
  have hh := (range_cost a).trans hm
  simp only [test,List.length_append,reset_length,lock_length,tail_length]
  omega

theorem test_positive (m : ℕ) (z : BitString (2^a)) : test m z ∈ sat.language := by
  rw [test,after_reset,semantics,read_prefix]
  refine ⟨signs z,?_⟩
  rw [CNF.eval_append,Bool.and_eq_true,lock_eval]
  exact ⟨fun _ _ => rfl,tail_eval _ _⟩

theorem test_model {P : Word} (ht : P ++ test m z ∈ sat.language) :
    ∃ τ, CNF.eval τ (formula (P ++ reset)) = true ∧ ∀ i, τ i.val = z i := by
  rw [test,← List.append_assoc,semantics,reset_decode,read_prefix] at ht
  obtain ⟨τ,hτ⟩ := ht
  rw [CNF.eval_append,Bool.and_eq_true,CNF.eval_append,Bool.and_eq_true,lock_eval] at hτ
  exact ⟨τ,hτ.1,fun i => (hτ.2.1 _ (List.mem_range.mpr i.isLt)).trans (dite_eq_left i.isLt)⟩

theorem test_projected {P : Word} (hx : (P ++ probe m).length = n)
    (ht : P ++ test m z ∈ sat.language) :
    Projected (P ++ probe m) (registers hx a) (touching a (formula (P ++ reset))).length z := by
  obtain ⟨τ,hτ,hz⟩ := test_model ht
  refine projected_of_model hx _ ?_ ?_ hτ hz
  · rw [probe,← List.append_assoc,reset_decode]
    exact fun _ h => List.mem_append_left _ h
  intro σ hσ
  rw [probe,← List.append_assoc,reset_decode,CNF.eval_append,tail_eval,Bool.and_true]
  exact hσ

def passes (f : Word → Bool) (P : Word) (m a : ℕ) :=
  univ.filter fun z : BitString (2^a) => f (P ++ test m z) = true

theorem few_passes {M : ℕ → ℕ} {P : Word} (hm : 23 ≤ m) (hp : P.length + m = n)
    (ht : thin M (P ++ probe m) = true) (a : ℕ) :
    M n * (passes (thin M) P m a).card <
      2^(2^a) * 2^((P.length+11)/scale a) := by
  have hx : (P ++ probe m).length = n := by rw [List.length_append,probe_length hm,hp]
  have he : ∀ z ∈ passes (thin M) P m a,
      Projected (P ++ probe m) (registers hx a) (touching a (formula (P ++ reset))).length z :=
    fun _ hz => test_projected hx (((thin_iff M rfl).mp (mem_filter.mp hz).2).1)
  exact (thin_projection hx ht _ he).trans_le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide)
      ((Nat.le_div_iff_mul_le (by unfold scale;positivity : 0 < scale a)).mpr (touching_bound a P))))

end Suffix

end CloudGeometry

end QGCT.Cycles
