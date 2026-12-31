module

public import QGCT.Quantum.SatTraceLayout

/-!
# Bit length of trace subcubes in the concrete verifier
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open Cslib.Encoding Cslib.Complexity Turing.MultiTapeTM
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

lemma wire_card : Fintype.card (Wire n k) = n+k := by
  rw [Fintype.card_congr (Wire.equivFin n k),Fintype.card_fin]

lemma width_lower (p : Program signature n k) : n+k ≤ width p := by
  have h : (visible (layout p)).length ≤ (layout p).length := List.length_filterMap_le ..
  rw [visible_layout,length_toList,card_univ,wire_card] at h
  exact h

lemma formula_length (p : Program signature n k) (s : Signs n k) :
    (formula p s).length = n+4*k := by
  have h := length_tseitinSatCNF [] n p.code 0
  simp only [tseitinSatCNF,List.mapIdx_nil,List.cons_append,List.nil_append,
    List.length_cons,List.length_nil,p.length_code] at h
  rw [formula,List.length_append,pins,List.length_map,length_toList,card_univ,wire_card]
  omega

lemma formula_width (p : Program signature n k) (s : Signs n k) (C : Clause ℕ)
    (hC : C ∈ formula p s) : C.length ≤ 3 ∧ ∀ l ∈ C, l.1 < n+k := by
  rw [formula,List.mem_append] at hC
  rcases hC with h | h
  · obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact ⟨by simp,fun l hl => (List.mem_singleton.mp hl).symm ▸ w.toNat_lt⟩
  obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
  refine ⟨by simp,?_⟩
  have hk : g.val < k := by simpa only [p.length_code] using g.isLt
  have ha (i : ℕ) : (p.code[g].2.getD i 0) < n+k := by
    by_cases hi : i < p.code[g].2.length
    · rw [List.getD_eq_getElem _ _ hi]
      have hu := ((code_wf p).getElem g g.isLt).2 _ (List.getElem_mem hi)
      omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
    exact Nat.zero_lt_of_lt (show n+g < n+k by omega)
  rintro ⟨v,b⟩ hl
  rcases mem_tseitinClause hl with rfl|rfl|rfl
  · exact Nat.add_lt_add_left hk n
  · exact ha 0
  · exact ha 1

lemma bounded_code {α : Type} (f : α ↪ List Bool) (l : List α)
    (h : ∀ a ∈ l, (f a).length ≤ m) :
    (encList f l).length ≤ l.length * (2*m+1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [encList_cons,List.length_append,length_delimit,List.length_cons,Nat.add_mul,
      Nat.one_mul]
    have hh := h a List.mem_cons_self
    have hi := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

/-- The overhead is logarithmic per input or gate, even counting all delimiters. -/
theorem width_upper (p : Program signature n k) :
    width p ≤ (n+4*k) * (24*(n+k).size+31) := by
  let s : Signs n k := fun _ => false
  let f := encProd encNat encBool
  have hc (C : Clause ℕ) (hC : C ∈ formula p s) :
      (encList f C).length ≤ 12*(n+k).size + 15 := by
    obtain ⟨hw,hi⟩ := formula_width p s C hC
    have hb (l : Literal ℕ) (hl : l ∈ C) : (f l).length ≤ 2*(n+k).size+2 := by
      have he := Nat.size_le_size (hi l hl).le
      simp only [f,length_encProd,Encoding.encBool_apply,Encoding.encNat_apply,Nat.size_eq_bits_len,
        List.length_cons,List.length_nil]
      omega
    refine (bounded_code f C hb).trans ?_
    exact (Nat.mul_le_mul_right _ hw).trans (by omega)
  have h := bounded_code (encList f) (formula p s) hc
  rw [formula_length] at h
  change (encCNF (formula p s)).length ≤ _ at h
  rw [← read_layout,List.length_map,show 2*(12*(n+k).size + 15)+1 = 24*(n+k).size+31 by omega] at h
  exact h

end QGCT.Quantum.SatTrace
