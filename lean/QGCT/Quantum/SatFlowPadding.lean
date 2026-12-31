module

public import QGCT.Quantum.SatFlowTemplate

/-!
# Dense parity projections for every sufficiently large SAT table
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

def taut (i : ℕ) : Clause ℕ := [(i,true),(i,false)]

lemma eval_taut (i : ℕ) (σ : ℕ → Bool) : (taut i).eval σ = true := by
  simp [taut]

lemma blocks (i a : ℕ) :
    (encCNF (List.replicate a (taut i))).length = a * (encCNF [taut i]).length := by
  induction a with
  | zero => simp [encCNF]
  | succ a ih =>
    rw [List.replicate_succ,show taut i :: List.replicate a (taut i) =
      [taut i] ++ List.replicate a (taut i) from rfl]
    have he : ∀ D E, encCNF (D ++ E) = encCNF D ++ encCNF E :=
      fun _ _ => encList_append _ _ _
    rw [he,List.length_append,ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

lemma filler (h : 740 ≤ L) : ∃ D : CNF ℕ, (encCNF D).length = L ∧ ∀ σ, D.eval σ = true := by
  let a := (4*L)%21
  let z := (L-37*a)/21
  refine ⟨List.replicate z (taut 0) ++ List.replicate a (taut 1),?_,?_⟩
  · have h₀ : (encCNF [taut 0]).length = 21 := by decide
    have h₁ : (encCNF [taut 1]).length = 37 := by decide
    have he : ∀ D E, encCNF (D ++ E) = encCNF D ++ encCNF E :=
      fun _ _ => encList_append _ _ _
    rw [he,List.length_append,blocks,blocks,h₀,h₁]
    unfold z a
    omega
  intro σ
  rw [CNF.eval_eq_true_iff]
  intro c hc
  rcases List.mem_append.mp hc with e|e
  · rw [(List.mem_replicate.mp e).2,eval_taut]
  rw [(List.mem_replicate.mp e).2,eval_taut]

lemma padding_iff {F D : CNF ℕ} (hd : ∀ σ, D.eval σ = true) :
    encCNF F ++ encCNF D ∈ Prefix.sat.language ↔ encCNF F ∈ Prefix.sat.language := by
  have he : encCNF (F ++ D) = encCNF F ++ encCNF D := encList_append _ _ _
  rw [← he,Prefix.sat_language]
  change cnfDecoder.decode (encCNF (F ++ D)) ∈ SAT ↔ cnfDecoder.decode (encCNF F) ∈ SAT
  rw [cnfDecoder.decode_enc,cnfDecoder.decode_enc,mem_SAT,mem_SAT,CNF.Satisfiable,
    CNF.Satisfiable]
  simp [hd]

theorem embed_at (hb : 0 < b) (hl : 3000*Count b+740 ≤ L) :
    ∃ e : BitString (Count b) → BitString L, Projection e ∧
      ∀ u, Prefix.sat.language.slice L (e u) = parity (Count b) u := by
  let w := design (parity b)
  have hw : w.length ≤ 3000*Count b := length_design hb _
  obtain ⟨D,hd,he⟩ := filler (show 740 ≤ L-w.length by omega)
  have hz : (w ++ plain (encCNF D)).length = L := by
    rw [List.length_append,plain,List.length_map,hd]
    omega
  refine ⟨_,projection _ hz,?_⟩
  intro u
  rw [Bool.eq_iff_iff,Language.slice_eq_true_iff,instance_list,fill_append,fill_plain]
  unfold w
  rw [fill_design,padding_iff he,parity_iff]

lemma ratio (hb : 0 < b) : Count (b+1) ≤ 4*Count b := by
  unfold Count Rows
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_left (2^b) hb]

lemma scale (hl : 6740 ≤ L) :
    ∃ b, 0 < b ∧ 3000*Count b + 740 ≤ L ∧ L ≤ 13000*Count b := by
  have hm : ∃ r, L < 3000*Count r+740 := by
    have hx : L ≤ Count L := Nat.le_mul_of_pos_left _ (by unfold Rows;positivity)
    exact ⟨L,by omega⟩
  let r := Nat.find hm
  have hr : L < 3000*Count r+740 := Nat.find_spec hm
  have hr₀ : r ≠ 0 := by intro e;rw [e] at hr;norm_num [Count,Rows] at hr;omega
  have hr₁ : r ≠ 1 := by intro e;rw [e] at hr;norm_num [Count,Rows] at hr;omega
  let j := r-1
  have hj : 0 < j := by unfold j;omega
  have he := Nat.find_min hm (show j < r by unfold j;omega)
  have hq := ratio hj
  rw [show r = j+1 by unfold j;omega] at hr
  have hx : 0 < Count j := by unfold Count Rows;positivity
  exact ⟨j,hj,by omega,by omega⟩

theorem dense_projection (hl : 6740 ≤ L) :
    ∃ n, L ≤ 13000*n ∧ ∃ e : BitString n → BitString L, Projection e ∧
      ∀ u, Prefix.sat.language.slice L (e u) = parity n u := by
  obtain ⟨b,hb,h₁,h₂⟩ := scale hl
  exact ⟨_,h₂,embed_at hb h₁⟩

end QGCT.Quantum.SatFlow
