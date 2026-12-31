module

public import QGCT.Cycles.SatCloudMinimax

/-!
# One uniform law for all words forcing a witness statistic

For any statistic on n-bit candidates, the classical label gives
exact truth values on every word forcing a nonexceptional value.
The entire statistic, including the first r witness positions as a
special case, has at most M exceptions under a cloud cap M.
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

def Law (f : Word → Bool) (n : ℕ) (c : Bool) (π : BitString n → I) (a : I) :=
  ∀ x : Word, x.length = n → (∀ w, Relay.row n x w = true → π w = a) →
    (x ∈ sat.language ↔ f x ≠ c)

def exceptions [Fintype I] (f : Word → Bool) (n : ℕ) (c : Bool) (π : BitString n → I) :=
  univ.filter fun a => ¬ Law f n c π a

theorem exceptional_cloud [Fintype I] {c : Bool} (hc : Unified f n c)
    (hd : NegativeColor f n c) (π : BitString n → I) :
    Nonempty (Cloud f n (exceptions f n c π).card) := by
  let S := exceptions f n c π
  have hh (i : S) : ∃ x : Word, x.length = n ∧ x ∈ sat.language ∧ f x = c ∧
      ∀ w, Relay.row n x w = true → π w = i.val := by
    by_contra! he
    apply (mem_filter.mp i.property).2
    intro x hx h
    refine ⟨fun hp hf => ?_,fun hn => ?_⟩
    · obtain ⟨w,hw,hne⟩ := he x hx hp hf
      exact hne (h w hw)
    by_contra hw
    exact hn (hc x hx hw)
  choose x hx hp he hs using hh
  have ht : Separated x n :=
    ⟨hx,hp,fun i j w hi hj => Subtype.ext ((hs i w hi).symm.trans (hs j w hj))⟩
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  exact ht.cloud hd e.toEmbedding fun _ => he _

theorem Cap.laws [Fintype I] {M : ℕ} (h : Cap f n M)
    (hn : 1 ≤ n) {c : Bool} (hc : Unified f n c) (π : BitString n → I) :
    (exceptions f n c π).card ≤ M := by
  have hd : NegativeColor f n c := ⟨blank n,blank_length _,blank_no hn,
    hc _ (blank_length _) (blank_no hn)⟩
  obtain ⟨C⟩ := exceptional_cloud hc hd π
  exact h _ C

theorem Cap.law [Fintype I] {M : ℕ} (h : Cap f n M)
    (hn : 1 ≤ n) {c : Bool} (hc : Unified f n c) (π : BitString n → I)
    (hs : M < Fintype.card I) : ∃ a, Law f n c π a := by
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card
    (show (exceptions f n c π).card < (univ : Finset I).card by
      rw [card_univ];exact (h.laws hn hc π).trans_lt hs)
  exact ⟨a,Classical.byContradiction (fun hh => ha (mem_filter.mpr ⟨mem_univ _,hh⟩))⟩

def first (r : ℕ) (w : BitString n) : BitString r :=
  fun i => (List.ofFn w).getD i.val false

def units (V : Fin r → ℕ) (z : BitString r) :=
  series fun i => atom (V i) (z i)

theorem units_vars (V : Fin r → ℕ) (z : BitString r) :
    (units V z).vars = List.ofFn V := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have he : units V z = atom (V 0) (z 0) ++ units (fun i => V i.succ) (fun i => z i.succ) := by
      simp [units,series,List.ofFn_succ]
    have ha (C D : CNF ℕ) : (C ++ D).vars = C.vars ++ D.vars := by simp [CNF.vars]
    rw [he,ha,ih,List.ofFn_succ]
    rfl

theorem force_first {V : Fin r → ℕ} (hV : Function.Injective V)
    {z : BitString r} {x : Word} {w : BitString n}
    (h : Relay.row n (encCNF (units V z) ++ x) w = true) : first r w = z := by
  let τ := SAT.assignment (formula (encCNF (units V z) ++ x)) (List.ofFn w)
  have he : CNF.eval τ (formula (encCNF (units V z) ++ x)) = true := h
  rw [read_prefix,CNF.eval_append,Bool.and_eq_true,units,eval_series] at he
  have ha (C D : CNF ℕ) : (C ++ D).vars = C.vars ++ D.vars := by simp [CNF.vars]
  funext i
  have hs : τ (V i) = z i := (eval_atom ..).mp (he.1 i)
  have hh := (List.nodup_ofFn.mpr hV).idxOf_getElem i.val
    (by rw [List.length_ofFn]; exact i.isLt)
  rw [List.getElem_ofFn] at hh
  unfold τ at hs
  rw [SAT.assignment,read_prefix,ha,units_vars,
    List.idxOf_append_of_mem (List.mem_ofFn.mpr ⟨i,rfl⟩),hh] at hs
  exact hs

theorem Law.units {c : Bool} {z : BitString r} (h : Law f n c (first r) z)
    {V : Fin r → ℕ} (hV : Function.Injective V) (x : Word)
    (hx : (encCNF (Suffix.units V z) ++ x).length = n) :
    (f (encCNF (Suffix.units V z) ++ x) ≠ c ↔
      ∃ τ, (∀ i, τ (V i) = z i) ∧ CNF.eval τ (formula x) = true) := by
  rw [← h _ hx (fun _ hw => force_first hV hw),semantics,read_prefix]
  simp only [CNF.eval_append,Bool.and_eq_true,Suffix.units,eval_series,eval_atom]

theorem fresh_units {V : Fin r → ℕ} (hV : Function.Injective V) (z : BitString r) (x : Word)
    (hf : ∀ i, V i ∉ (formula x).vars) :
    encCNF (units V z) ++ x ∈ sat.language ↔ x ∈ sat.language := by
  rw [semantics,semantics,read_prefix]
  simp only [CNF.eval_append,Bool.and_eq_true,units,eval_series,eval_atom]
  constructor
  · rintro ⟨τ,_,ht⟩
    exact ⟨τ,ht⟩
  rintro ⟨τ,hτ⟩
  let σ := fun v : ℕ => if h : ∃ i, V i = v then z h.choose else τ v
  refine ⟨σ,fun i => ?_,?_⟩
  · have hv : ∃ j, V j = V i := ⟨i,rfl⟩
    rw [show σ (V i) = z hv.choose from dite_eq_left hv,hV hv.choose_spec]
  refine (CNF.eval_congr (σ := σ) ?_).trans hτ
  intro v hv
  exact dite_eq_right (by rintro ⟨i,rfl⟩; exact hf i hv)

end Suffix

end CloudGeometry

end QGCT.Cycles
