module

public import QGCT.Quantum.SatFlowLookup
public import CslibFrontier.Foundations.Data.List.Counting

/-!
# Linear length of the dense parity restriction including all delimiters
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


variable {f : BitString b → Bool} {u : BitString (Count b)}

lemma count_clauses (f : BitString b → Bool) (u : BitString (Count b)) :
    (instanceCNF f u).length = 15*Rows b+4 := by
  have ht := SatTrace.formula_length (combine (Rows b)) (fun _ => false)
  rw [SatTrace.formula,List.length_append,SatTrace.pins,List.length_map,
    length_toList,card_univ,SatTrace.wire_card] at ht
  have hq : (queries u).length = 2*Rows b := by
    rw [queries,List.length_flatMap_of_forall_length_eq (k:=2) (fun _ _ => rfl),
      length_toList,card_univ,Fintype.card_fin]
    omega
  rw [instanceCNF,List.length_append,hq,fixed,List.length_append,List.length_append,
    table,List.length_map,length_toList,card_univ,SatTrace.words,List.length_cons,List.length_nil]
  unfold Rows at *
  omega

lemma wire_size {j : ℕ} (h : j < Rows b + (4*Rows b + 1)) : j.size ≤ b+4 := by
  have hu := address_lower (fun _ : Fin b => false)
  rw [← address_size (fun _ : Fin b => false)]
  have ht : 0 < 2^b := by positivity
  exact Nat.size_le_size (by unfold Rows at h;omega)

lemma clause_size (f : BitString b → Bool) (u : BitString (Count b))
    {D : Clause ℕ} (hd : D ∈ instanceCNF f u) :
    D.length ≤ 3 ∧ ∀ l ∈ D, l.1.size ≤ b+4 := by
  rw [instanceCNF,List.mem_append] at hd
  rcases hd with h|h
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    have he := wire_size (b:=b) (j:=i.val) (by omega)
    simp [pair] at hi
    rcases hi with rfl|rfl <;> simp [he,address_size]
  rw [fixed,List.mem_append,List.mem_append] at h
  rcases h with (h|h)|h
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    simp [address_size]
  · obtain rfl := List.mem_singleton.mp h
    have ht := wire_size (b:=b) (last (Rows b)).toNat_lt
    simp [ht]
  obtain ⟨hD,hw⟩ := SatTrace.formula_width (combine (Rows b)) (fun _ => false) D
    (List.mem_append_right _ h)
  exact ⟨hD,fun l hl => wire_size (hw _ hl)⟩

theorem instance_length (hb : 0 < b) (f : BitString b → Bool) (u : BitString (Count b)) :
    (encCNF (instanceCNF f u)).length ≤ 3000 * Count b := by
  let g := encProd encNat encBool
  have hc (D : Clause ℕ) (hD : D ∈ instanceCNF f u) :
      (encList g D).length ≤ 12*(b+4)+15 := by
    obtain ⟨hw,hi⟩ := clause_size f u hD
    have hl (l : Literal ℕ) (h : l ∈ D) : (g l).length ≤ 2*(b+4)+2 := by
      have he := hi l h
      simp only [g,length_encProd,Encoding.encBool_apply,Encoding.encNat_apply,
        Nat.size_eq_bits_len,List.length_cons,List.length_nil]
      omega
    refine (SatTrace.bounded_code g D hl).trans ?_
    exact (Nat.mul_le_mul_right _ hw).trans (by omega)
  have h := SatTrace.bounded_code (encList g) (instanceCNF f u) hc
  have ha : 0 < Rows b := by unfold Rows;positivity
  rw [count_clauses] at h
  calc
    _ ≤ _ := h
    _ ≤ (19*Rows b)*(151*b) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2869 * Count b := by unfold Count;ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end QGCT.Quantum.SatFlow
