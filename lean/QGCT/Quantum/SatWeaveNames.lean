module

public import QGCT.Quantum.SatWeaveInput

/-!
# Address numbers and the actual binary decoder
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

namespace Schema

variable (S : Schema)

def dynamic (v : Bool) (w : BitString c) := Nat.bit v (address w)

lemma dynamic_bits (v : Bool) (w : BitString c) :
    (dynamic v w).bits = v :: (List.ofFn w ++ (8:ℕ).bits) := by
  have hw : 0 < address w := lt_of_lt_of_le (by positivity) (address_lower w)
  rw [dynamic,Nat.bits_append_bit _ _ (by omega),address,tag_bits]

lemma dynamic_lt (v : Bool) (w : BitString c) : dynamic v w < 32*2^c := by
  have h := Nat.lt_size_self (address w)
  rw [address_size,pow_add] at h
  have ht : v.toNat ≤ 1 := by cases v <;> decide
  rw [dynamic,Nat.bit_val]
  norm_num at h
  omega

def code : S.Name → ℕ
  | .inl l => 32*2^S.c + (Fintype.equivFin S.Fixed l).val
  | .inr (v,w) => dynamic v w

lemma code_inj : Function.Injective S.code := by
  rintro (i|⟨r,x⟩) (j|⟨s,y⟩) h
  · rw [code,code,Nat.add_left_cancel_iff] at h
    exact congrArg Sum.inl ((Fintype.equivFin S.Fixed).injective (Fin.ext h))
  · rw [code,code] at h
    have := dynamic_lt s y
    omega
  · rw [code,code] at h
    have := dynamic_lt r x
    omega
  rw [code,code] at h
  have he := congrArg Nat.bits h
  rw [dynamic_bits,dynamic_bits] at he
  obtain ⟨rfl,hu⟩ := List.cons.inj he
  rw [List.ofFn_injective (List.append_cancel_right hu)]

lemma fixed_card :
    Fintype.card S.Fixed = S.b*(S.p+1) + (2^S.a+2^S.z) := by
  simp [Fixed,Block,Left,Right]

lemma code_size (h : 32*2^S.c + (S.b*(S.p+1) + (2^S.a+2^S.z)) ≤ 2^k)
    (v : S.Name) : (S.code v).size ≤ k := by
  apply Nat.size_le.mpr
  refine lt_of_lt_of_le ?_ h
  rcases v with i|⟨r,w⟩
  · rw [code,← fixed_card]
    exact Nat.add_lt_add_left (Fintype.equivFin S.Fixed i).isLt _
  rw [code]
  exact (dynamic_lt r w).trans_le (Nat.le_add_right _ _)

open Cslib.Encoding Cslib.Complexity Turing.MultiTapeTM

def formula (x : BitString (S.length m)) :=
  CNF.relabel S.code (S.clauses (S.source x) (S.data x))

theorem language_iff (h : m ≤ S.p*S.c) (x : BitString (S.length m)) :
    encCNF (S.formula x) ∈ Prefix.sat.language ↔ andreev S.b m x = true := by
  rw [Prefix.sat_language]
  change cnfDecoder.decode (encCNF (S.formula x)) ∈ SAT ↔ _
  rw [cnfDecoder.decode_enc,mem_SAT,formula,CNF.satisfiable_relabel S.code_inj]
  exact S.andreev_iff h x

end Schema

end QGCT.Quantum.SatWeave
