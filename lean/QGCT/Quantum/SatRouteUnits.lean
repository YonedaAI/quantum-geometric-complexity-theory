module

public import QGCT.Quantum.SatRouteLayout

/-!
# One two-list disjointness instance inside the fixed binary SAT language
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Function
open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped Classical

namespace QGCT.Quantum.SatRoute

variable {h n b L : ℕ} {I : Type}

open SatFlow (address address_lower)

/-- A promise on exact CSLib encodings, with no malformed inputs. -/
def Units (F : CNF ℕ) := ∀ c ∈ F, List.length c = 1

def Valid (x : BitString L) := ∃ F, List.ofFn x = encCNF F ∧ Units F

/-- Uniqueness on occurring variables only. This says nothing about
unused bits of a padded verifier witness. -/
theorem Units.unique {F : CNF ℕ} (h : Units F) {τ υ : ℕ → Bool}
    (hτ : F.eval τ = true) (hυ : F.eval υ = true) {i : ℕ} (hi : i ∈ F.vars) :
    τ i = υ i := by
  obtain ⟨c,hc,v,hv⟩ := CNF.mem_vars.mp hi
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp (h c hc)
  subst c
  have he := List.mem_singleton.mp hv
  subst a
  have h₁ := (CNF.eval_eq_true_iff τ F).mp hτ _ hc
  have h₂ := (CNF.eval_eq_true_iff υ F).mp hυ _ hc
  simp only [Clause.eval] at h₁ h₂
  simp at h₁ h₂
  exact h₁.trans h₂.symm

def padding (a m : ℕ) : CNF ℕ :=
  List.replicate a [(0,true)] ++ List.replicate m [(1,true)]

lemma repeats (a i : ℕ) :
    (encCNF (List.replicate a [(i,true)])).length = a * (encCNF [[(i,true)]]).length := by
  induction a with
  | zero => simp [encCNF]
  | succ a ih =>
    have he : encCNF (List.replicate (a+1) [(i,true)]) =
        encCNF [[(i,true)]] ++ encCNF (List.replicate a [(i,true)]) := by
      rw [List.replicate_succ]
      exact encList_append _ [[(i,true)]] _
    rw [he,List.length_append,ih,Nat.add_mul,one_mul,add_comm]

lemma padding_length (a m : ℕ) : (encCNF (padding a m)).length = 11*a+19*m := by
  have he : encCNF (padding a m) = encCNF (List.replicate a [(0,true)]) ++
      encCNF (List.replicate m [(1,true)]) := encList_append _ _ _
  rw [he,List.length_append,repeats,repeats,
    show (encCNF [[(0,true)]]).length = 11 by decide,
    show (encCNF [[(1,true)]]).length = 19 by decide]
  ring

lemma available (hL : 190 ≤ L) : ∃ a m, (encCNF (padding a m)).length = L := by
  refine ⟨(L-19*((7*L)%11))/11,(7*L)%11,?_⟩
  rw [padding_length]
  omega

lemma units_padded (x : Raw n b → Bool) (a m : ℕ) :
    Units (formula x ++ padding a m) := by
  intro c hc
  simp only [formula,units,padding,List.mem_append,List.mem_replicate,List.mem_ofFn] at hc
  rcases hc with ((⟨_,rfl⟩|⟨_,rfl⟩)|(⟨_,rfl⟩|⟨_,rfl⟩)) <;> rfl

lemma padded_iff (x : Raw n b → Bool) (a m : ℕ) :
    formula x ++ padding a m ∈ SAT ↔ Apart x := by
  constructor
  · rintro ⟨τ,ht⟩
    rw [CNF.eval_append,Bool.and_eq_true_iff] at ht
    exact (formula_iff _).mp ⟨τ,ht.1⟩
  intro h
  obtain ⟨τ,ht⟩ := (formula_iff _).mpr h
  let υ := fun i => if i < 2 then true else τ i
  have he (s : Bool) (i : Fin n) : υ (address (item x s i)) = τ (address (item x s i)) := by
    have ha := address_lower (item x s i)
    have hp := Nat.one_le_two_pow (n:=b)
    unfold υ
    split <;> first | omega | rfl
  refine ⟨υ,?_⟩
  rw [CNF.eval_append,Bool.and_eq_true_iff,eval_formula]
  simp_rw [he]
  refine ⟨(eval_formula _ _).mp ht,?_⟩
  rw [CNF.eval_eq_true_iff]
  intro c hc
  simp only [padding,List.mem_append,List.mem_replicate] at hc
  rcases hc with (⟨_,rfl⟩|⟨_,rfl⟩) <;> simp [υ]

/-- Exact, occurrence-once two-list restriction. The coefficient 16
includes both records and all three levels of delimiters. -/
theorem pin_apart (hL : width n b + 190 ≤ L) :
    ∃ e : Raw n b ↪ Fin L, ∃ pad : BitString L, ∀ x,
      Valid (extend e x pad) ∧ (Prefix.sat.language.slice L (extend e x pad) = true ↔ Apart x) := by
  obtain ⟨a,m,hm⟩ := available (show 190 ≤ L-width n b by omega)
  let w := layout n b ++ fixed (encCNF (padding a m))
  have hw : w.length = L := by
    simp only [w,List.length_append,layout_length,fixed,List.length_map,hm]
    omega
  obtain ⟨e,p,hp⟩ := positions w hw (fun i => by simp [w,count_layout])
  refine ⟨e,p,fun x => ?_⟩
  have he : List.ofFn (extend e x p) = encCNF (formula x ++ padding a m) := by
    rw [hp]
    unfold w
    rw [render_append,render_layout,render_fixed]
    exact (encList_append _ _ _).symm
  refine ⟨⟨_,he,units_padded _ _ _⟩,?_⟩
  rw [Language.slice_eq_true_iff,he,Prefix.sat_language]
  change cnfDecoder.decode (encCNF (formula x ++ padding a m)) ∈ SAT ↔ _
  rw [cnfDecoder.decode_enc,padded_iff]

end QGCT.Quantum.SatRoute
