module

public import QGCT.Cycles.SatCloudRecord

/-!
# Quantitative coding bounds for long clauses

For each fixed accuracy, choose a size threshold b and split literal
occurrences at b. A long occurrence pays for its own markers. The
remaining distinct signed addresses number at most twice 2^b per
clause. Charge that expense to a single much longer address.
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

namespace Cut
open QGCT.Catalog.Split (Name number number_inj number_length reject accept)
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

namespace Summary
variable {w u v z : Word} {A B : CNF ℕ} {C D : Clause ℕ} {τ : ℕ → Bool}

def tax (q : ℕ) := q*(q+3)

def threshold (q : ℕ) := 2*(tax q+1)*2^(tax q)+2*q

theorem mass_dedup (C : Clause ℕ) : mass C.dedup ≤ mass C :=
  ((List.dedup_sublist C).map (fun l : Literal ℕ => l.1.size)).sum_le_sum
    (fun _ _ => Nat.zero_le _)

theorem count_literal (C : Clause ℕ) :
    C.dedup.length ≤ 2*(C.map Prod.fst).dedup.length := by
  have he : C.toFinset ⊆ (C.map Prod.fst).toFinset ×ˢ (univ : Finset Bool) := by
    intro l hl
    exact mem_product.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem
      (List.mem_toFinset.mp hl)),mem_univ _⟩
  have hh := card_le_card he
  rw [card_product,card_univ,Fintype.card_bool,List.card_toFinset,List.card_toFinset,mul_comm] at hh
  exact hh

theorem literal_tax (C : Clause ℕ) (b : ℕ) :
    b*C.dedup.length ≤ 2*(b+1)*2^b + 2*mass C := by
  have ht := distinct_weight b (C.map Prod.fst)
  unfold scale at ht
  have he : ((C.map Prod.fst).map Nat.size).sum = mass C := by
    simp [mass,Function.comp_def]
  rw [he] at ht
  nlinarith only [ht,Nat.mul_le_mul_left (b+1) (count_literal C),Nat.zero_le C.dedup.length]

theorem record_cost (hq : 1 ≤ q) (C : Clause ℕ) :
    q*(clauseCode q C).length ≤ (q+1)*mass C + tax q*C.length + q := by
  induction C with
  | nil => simp [clauseCode,seq,mass]
  | cons l C ih =>
    have he := packet_bound hq (encNat l.1)
    have hh : (encNat l.1).length = l.1.size := by rw [Encoding.encNat_apply,Nat.size_eq_bits_len]
    rw [hh] at he
    rw [clauseCode,seq,List.length_cons,List.length_append,literal,List.length_cons,
      List.length_cons,mass,List.map_cons,List.sum_cons,← mass]
    unfold clauseCode tax at *
    nlinarith only [he,ih]

theorem trimmed_cost (hq : 1 ≤ q) (C : Clause ℕ) :
    q*((clauseCode q C.dedup).length+1) ≤ (q+3)*mass C + threshold q := by
  unfold threshold
  nlinarith only [record_cost hq C.dedup,literal_tax C (tax q),
    Nat.mul_le_mul_left (q+1) (mass_dedup C)]

theorem large_cost (hq : 1 ≤ q) (hc : far (threshold q) C) :
    q*((clauseCode q C.dedup).length+1) ≤ (q+4)*mass C := by
  have he := far_weight hc
  have hh : weight C = 8*mass C := by simp [weight,mass,Function.comp_def]
  rw [hh,scale] at he
  nlinarith only [trimmed_cost hq C,he]

theorem cnf_cons (q : ℕ) (C : Clause ℕ) (A : CNF ℕ) :
    (cnfCode q (C::A)).length = ((clauseCode q C).length+1) + (cnfCode q A).length := by
  simp only [cnfCode,seq,List.length_cons,List.length_append]
  omega

theorem wide_cost (hq : 1 ≤ q) (A : CNF ℕ) :
    q*(cnfCode q (wide (threshold q) A)).length ≤ (q+4)*load A + q := by
  induction A with
  | nil => simp [wide,touching,cnfCode,seq,load]
  | cons C A ih =>
    rw [load,List.map_cons,List.sum_cons,← load]
    unfold wide touching
    rw [List.filter_cons]
    by_cases hc : far (threshold q) C
    · rw [ite_eq_left (decide_eq_true hc),List.map_cons,cnf_cons,mul_add]
      exact (Nat.add_le_add (large_cost hq hc) ih).trans (by rw [mul_add,add_assoc])
    rw [ite_eq_right (by simp [hc])]
    exact ih.trans (by rw [mul_add];omega)

def rawCode (q : ℕ) (X : Content) :=
  cnfCode q (records (threshold q) X) ++ packet q X.digits

theorem raw_cost (hq : 1 ≤ q) (X : Content) :
    q*(rawCode q X).length ≤ (q+4)*X.cost + threshold q + q*(q+2) := by
  rw [rawCode,List.length_append,records,cnf_cons,Content.cost]
  nlinarith only [trimmed_cost hq X.pending,wide_cost hq X.closed,
    packet_bound hq X.digits,Nat.zero_le (mass X.pending),Nat.zero_le X.digits.length]


end Summary

end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
