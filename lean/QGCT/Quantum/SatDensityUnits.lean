module

public import QGCT.Quantum.SatDensityBase

/-!
# Exact support costs and cardinality layers on unit clauses
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open QGCT.Quantum.SatRoute QGCT.Quantum.SatRobust
open scoped Classical

namespace QGCT.Quantum.SatEntropy

variable {L : ℕ} {F : CNF ℕ}

lemma unit_cons_length (v : ℕ) (s : Bool) (F : CNF ℕ) :
    (encCNF ([(v,s)] :: F)).length = unitCost v + (encCNF F).length := by
  have he : (encCNF [[(v,s)]]).length = unitCost v := by
    simp [unitCost,encCNF,Encoding.encNat_apply,Nat.size_eq_bits_len]
    omega
  change (encCNF ([[(v,s)]] ++ F)).length = _
  rw [concat,List.length_append,he]

lemma unit_cons_names (v : ℕ) (s : Bool) (F : CNF ℕ) :
    names ([(v,s)] :: F) = insert v (names F) := by
  ext i
  simp [names,CNF.vars]

theorem sunny_pad {S : Finset ℕ} {N : ℕ} (h : weightOf S + 190 ≤ N) :
    ∃ F : CNF ℕ, Sunny F ∧ (encCNF F).length = N ∧ S ⊆ names F ∧
      names F ⊆ insert 0 (insert 1 S) := by
  induction S using Finset.induction_on generalizing N with
  | empty =>
    obtain ⟨a,m,he⟩ := available (by omega : 190 ≤ N)
    refine ⟨padding a m,⟨?_,?_⟩,he,empty_subset _,?_⟩
    · intro c hc
      simp only [padding,List.mem_append,List.mem_replicate] at hc
      rcases hc with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
    · rw [CNF.eval_eq_true_iff]
      intro c hc
      simp only [padding,List.mem_append,List.mem_replicate] at hc
      rcases hc with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp
    intro v hv
    simp only [names,List.mem_toFinset,CNF.mem_vars] at hv
    obtain ⟨c,hc,b,hb⟩ := hv
    simp only [padding,List.mem_append,List.mem_replicate] at hc
    rcases hc with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp at hb <;> simp [hb.1]
  | @insert v S hv ih =>
    rw [weightOf,sum_insert hv] at h
    obtain ⟨F,hf,he,hl,hu⟩ := ih
      (show weightOf S + 190 ≤ N-unitCost v by unfold weightOf;omega)
    refine ⟨[(v,true)] :: F,⟨?_,?_⟩,?_,?_,?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · rfl
      exact hf.1 _ hc
    · change CNF.eval _ ([[(v,true)]] ++ F) = true
      rw [CNF.eval_append,hf.2]
      simp
    · rw [unit_cons_length,he]
      omega
    · rw [unit_cons_names]
      exact insert_subset_insert _ hl
    rw [unit_cons_names,insert_comm 1 v,insert_comm 0 v]
    exact insert_subset_insert _ hu


lemma unit_names_weight (h : Units F) : weightOf (names F) ≤ (encCNF F).length := by
  induction F with
  | nil => simp [names,CNF.vars,weightOf]
  | cons c F ih =>
    obtain ⟨⟨v,s⟩,rfl⟩ := List.length_eq_one_iff.mp (h c (List.mem_cons_self ..))
    have ht := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    rw [unit_cons_length,unit_cons_names]
    by_cases hv : v ∈ names F
    · rw [insert_eq_of_mem hv]
      exact ht.trans (Nat.le_add_left _ _)
    rw [weightOf,sum_insert hv]
    exact Nat.add_le_add_left ht _

theorem valid_weight {L : ℕ} {x : BitString L} (hx : SatRoute.Valid x) :
    weightOf (keys x) ≤ L := by
  obtain ⟨F,hf,hu⟩ := hx
  rw [keys,hf,cnfDecoder.decode_enc]
  have he := congrArg List.length hf
  rw [List.length_ofFn] at he
  exact (unit_names_weight hu).trans_eq he.symm

/-- Choose one erroneous word for each support. At each fixed support
cardinality the chosen representatives form an antichain. -/
theorem support_layer {L : ℕ} {σ : Signature} (C : Circuit σ L 1) (B : Interpretation σ Bool) :
    ((wrong C B).image keys).card ≤ (L+1)*errorWidth C B := by
  let W := (wrong C B).image keys
  have hm : Set.MapsTo Finset.card (↑W : Set (Finset ℕ)) ↑(range (L+1)) := by
    intro S hS
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
    exact mem_range.mpr (Nat.lt_succ_of_le
      ((weight_card _).trans (valid_weight (mem_filter.mp hx).2.1)))
  have hh (S : Finset ℕ) (hS : S ∈ W) : ∃ x ∈ wrong C B, keys x = S :=
    mem_image.mp hS
  choose! e he hk using hh
  have hl (i : ℕ) : (W.filter fun S => S.card = i).card ≤ errorWidth C B := by
    let U := W.filter fun S => S.card = i
    have hj : Set.InjOn e ↑U := by
      intro S hS T hT h
      exact (hk S (mem_filter.mp hS).1).symm.trans
        ((congrArg keys h).trans (hk T (mem_filter.mp hT).1))
    have hu : U.image e ⊆ wrong C B := by
      intro x hx
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hx
      exact he S (mem_filter.mp hS).1
    have ha : Independent (U.image e) := by
      intro x hx y hy hs
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hx
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hy
      obtain ⟨hS,hs'⟩ := mem_filter.mp hS
      obtain ⟨hT,ht'⟩ := mem_filter.mp hT
      rw [support_eq,support_eq,hk S hS,hk T hT,coe_subset] at hs
      exact congrArg e (eq_of_subset_of_card_le hs (ht'.trans hs'.symm).le)
    exact (card_image_of_injOn hj).symm.trans_le
      (le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hu,ha⟩))
  rw [card_eq_sum_card_fiberwise hm]
  exact (sum_le_sum (fun i _ => hl i)).trans_eq (by simp)

end QGCT.Quantum.SatEntropy
