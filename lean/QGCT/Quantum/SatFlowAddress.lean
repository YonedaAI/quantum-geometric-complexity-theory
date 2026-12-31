module

public import QGCT.Quantum.SatFlowParity

/-!
# Dense primary bits through binary variable addresses
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- Ordinary variable numbers with a four-bit fixed tag above b address
bits, disjoint from the wires of the aggregation circuit. -/
def tag (l : List Bool) := l.foldr Nat.bit 8

lemma tag_lower (l : List Bool) : 8 * 2^l.length ≤ tag l := by
  induction l with
  | nil => simp [tag]
  | cons x l ih =>
    rw [List.length_cons,pow_succ]
    change _ ≤ Nat.bit x (tag l)
    rw [Nat.bit_val]
    omega

lemma tag_bits (l : List Bool) : (tag l).bits = l ++ (8:ℕ).bits := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (Nat.bit x (tag l)).bits = _
    have h : 0 < tag l := lt_of_lt_of_le (by positivity) (tag_lower l)
    rw [Nat.bits_append_bit _ _ (by omega),ih]
    rfl

def address (u : BitString b) := tag (List.ofFn u)

lemma address_inj : Function.Injective (address (b:=b)) := by
  intro u v h
  rw [address,address] at h
  have ht := congrArg Nat.bits h
  rw [tag_bits,tag_bits] at ht
  exact List.ofFn_injective (List.append_cancel_right ht)

lemma address_lower (u : BitString b) : 8 * 2^b ≤ address u := by
  have h := tag_lower (List.ofFn u)
  rw [List.length_ofFn] at h
  exact h

lemma address_size (u : BitString b) : (address u).size = b+4 := by
  rw [← Nat.size_eq_bits_len,address,tag_bits,List.length_append,List.length_ofFn]
  rfl

def row (x : BitString (n*b)) (i : Fin n) : BitString b :=
  fun j => x (finProdFinEquiv (i,j))

lemma row_parity (x : BitString (n*b)) :
    parity n (fun i => parity b (row x i)) = parity (n*b) x := by
  simp only [parity,parityOn_eq_sum,row]
  rw [← Fintype.sum_prod_type',Equiv.sum_comp finProdFinEquiv]

def combine (n : ℕ) := xorChainProgram false n (id : Fin n → Fin n)

def last (n : ℕ) : Wire n (4*n + 1) := .gate (Fin.last (4*n))

lemma combine_eval (x : BitString n) :
    SatTrace.trace (combine n) x (last n) = parity n x := by
  rw [SatTrace.trace,combine,last,trace_xorChainProgram,Bool.false_xor]
  rfl

lemma separated (u : BitString b) (w : Wire (2^b) (4*2^b+1)) :
    w.toNat < address u := by
  have h := address_lower u
  have he := w.toNat_lt
  have ht : 0 < 2^b := by positivity
  omega

end QGCT.Quantum.SatFlow
