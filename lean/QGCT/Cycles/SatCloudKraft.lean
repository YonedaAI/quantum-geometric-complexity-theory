module

public import QGCT.Cycles.SatCloudNames

/-!
# A Kraft inequality for unrestricted SAT verifier rows

A satisfying assignment can be fixed on the first witness occurrence
of each variable. All other witness bits remain free. This bounds
every orthogonal family, without any condition on its classical bit.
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


open QGCT.Deletion (formula)

abbrev Accepted (x : Word) (n : ℕ) := {w : BitString n // row n x w = true}

theorem occurrences (x : Word) : (formula x).vars.length ≤ x.length := by
  have h : 2*(formula x).vars.length ≤ x.length := decoded x
  omega

theorem acceptance_budget (x : Word) (hx : x.length = n) (hp : x ∈ sat.language) :
    2^n ≤ Fintype.card (Accepted x n) * 2^(distinct x) := by
  obtain ⟨w,hw⟩ := (row_iff hx).mp hp
  let S := (formula x).vars.toFinset
  have ho := (occurrences x).trans hx.le
  let idx : S → Fin n := fun j => ⟨(formula x).vars.idxOf j.val,
    (List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp j.property)).trans_le ho⟩
  let patch (v : BitString n) : BitString n :=
    fun i => if i ∈ Set.range idx then w i else v i
  have ok (v : BitString n) : row n x (patch v) = true := by
    change (formula x).eval (SAT.assignment (formula x) (List.ofFn (patch v))) = true
    refine Eq.trans (CNF.eval_congr (τ := SAT.assignment (formula x) (List.ofFn w)) ?_) hw
    intro j hj
    let s : S := ⟨j,List.mem_toFinset.mpr hj⟩
    have hi := (List.idxOf_lt_length_iff.mpr hj).trans_le ho
    rw [SAT.assignment,SAT.assignment,List.getD_eq_getElem _ _ (by rwa [List.length_ofFn]),
      List.getD_eq_getElem _ _ (by rwa [List.length_ofFn]),List.getElem_ofFn,List.getElem_ofFn]
    exact ite_eq_left (show idx s ∈ Set.range idx from ⟨s,rfl⟩)
  let encode : BitString n → Accepted x n × (S → Bool) :=
    fun v => (⟨patch v,ok v⟩,v ∘ idx)
  have hi : Function.Injective encode := by
    intro v u e
    funext i
    by_cases h : i ∈ Set.range idx
    · obtain ⟨j,rfl⟩ := h
      exact congrFun (congrArg Prod.snd e) j
    have he : patch v i = patch u i := congrFun (congrArg (fun z => z.1.val) e) i
    simpa only [patch,ite_eq_right h] using he
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,BitString,
    Fintype.card_fin,Fintype.card_coe,distinct,S] using Fintype.card_le_of_injective encode hi

theorem acceptance_lower (x : Word) (hx : x.length = n) (hp : x ∈ sat.language) :
    2^(n-distinct x) ≤ Fintype.card (Accepted x n) := by
  have ht : distinct x ≤ n :=
    (List.toFinset_card_le _).trans ((occurrences x).trans hx.le)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(distinct x) by positivity)
  rw [← pow_add,Nat.sub_add_cancel ht]
  exact acceptance_budget x hx hp

variable {I : Type} [Fintype I] {Y : I → Word}

theorem Separated.witness_card (h : Separated Y n) :
    ∑ i, Fintype.card (Accepted (Y i) n) ≤ 2^n := by
  let value : (Σ i, Accepted (Y i) n) → BitString n := fun z => z.2.val
  have hi : Function.Injective value := by
    rintro ⟨i,⟨w,hw⟩⟩ ⟨j,⟨v,hv⟩⟩ e
    change w = v at e
    subst v
    have := h.disjoint i j w hw hv
    subst j
    rfl
  simpa only [Fintype.card_sigma,BitString,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin] using Fintype.card_le_of_injective value hi

theorem Separated.kraft (h : Separated Y n) :
    ∑ i, 2^(n-distinct (Y i)) ≤ 2^n :=
  (sum_le_sum (fun i _ => acceptance_lower _ (h.lengths i) (h.positive i))).trans h.witness_card

theorem Separated.ceiling (h : Separated Y n) (a : ℕ) :
    Fintype.card I ≤ 2^(CloudGeometry.ceiling n a) := by
  have hu (i : I) : distinct (Y i) ≤ CloudGeometry.ceiling n a := by
    simpa only [h.lengths] using distinct_le (Y i) a
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^n)
  calc
    _ = ∑ _i : I, (2:ℕ)^n := by simp
    _ ≤ ∑ i, Fintype.card (Accepted (Y i) n) * 2^(CloudGeometry.ceiling n a) :=
      sum_le_sum (fun i _ => (acceptance_budget _ (h.lengths i) (h.positive i)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hu i))))
    _ ≤ _ := by
      rw [← sum_mul,mul_comm (2^(CloudGeometry.ceiling n a))]
      exact Nat.mul_le_mul_right _ h.witness_card

theorem cloud_ceiling (C : Cloud f n r) (a : ℕ) : r ≤ 2^(ceiling n a) := by
  have h : Separated C.sample n := ⟨C.sample_length,C.light,C.orthogonal⟩
  simpa using h.ceiling a


end CloudGeometry

end QGCT.Cycles
