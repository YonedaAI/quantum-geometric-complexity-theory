module

public import QGCT.Cycles.SatCloudPairNames

/-!
# Realizing every symmetric pin choice as a short prefix

The first r positions in every accepting witness recover the entire
sign vector. The remaining constraints only close the address pairs
and set the two shortest names to true.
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

namespace Census

def extra (b : ℕ) (z : BitString r) (s : Bool) : CNF ℕ :=
  if (count z s)%2 = 1 then atom (base b s + count z s) s else []

def close (b : ℕ) (z : BitString r) : CNF ℕ :=
  atom 0 true ++ (atom 1 true ++ (extra b z false ++ extra b z true))

def lead (b : ℕ) (z : BitString r) := units (address b z) z

theorem extra_eval (b : ℕ) (z : BitString r) (s : Bool) (τ : ℕ → Bool) :
    CNF.eval τ (extra b z s) = true ↔
      (count z s)%2 = 1 → τ (base b s + count z s) = s := by
  unfold extra
  split
  · rename_i h
    rw [eval_atom,h,eq_self,true_implies]
  rename_i h
  exact iff_of_true rfl (fun he => False.elim (h he))

theorem lead_eval (b : ℕ) (z : BitString r) (τ : ℕ → Bool) :
    CNF.eval τ (lead b z) = true ↔ ∀ s : Bool, ∀ v < count z s, τ (base b s + v) = s := by
  simp only [lead,units,eval_series,eval_atom]
  constructor
  · intro h s v hv
    let e := Fintype.equivFin (Group z s)
    let i := e.symm ⟨v,hv⟩
    have he := h i.val
    rw [address_eq b z i,i.property] at he
    simpa only [i,e,Equiv.apply_symm_apply] using he
  intro h i
  exact h _ _ (Fin.isLt _)

theorem pair_eval (b : ℕ) (z : BitString r) (τ : ℕ → Bool) :
    CNF.eval τ (lead b z) = true ∧ CNF.eval τ (close b z) = true ↔
      restriction b z τ := by
  simp only [lead_eval,close,CNF.eval_append,Bool.and_eq_true,eval_atom,extra_eval,restriction]
  constructor
  · rintro ⟨h,h₀,h₁,hf,ht⟩
    refine ⟨h₀,h₁,fun s v hv => ?_⟩
    unfold size at hv
    by_cases hh : v < count z s
    · exact h _ _ hh
    rw [show v = count z s by omega]
    cases s
    · exact hf (by omega)
    exact ht (by omega)
  rintro ⟨h₀,h₁,h⟩
  exact ⟨fun s v hv => h _ _ (by unfold size;omega),h₀,h₁,
    fun he => h _ _ (by unfold size;omega),fun he => h _ _ (by unfold size;omega)⟩

theorem lead_length (z : BitString r) (hr : r < 2^b) :
    (encCNF (lead b z)).length = r*(8*b+27) := by
  refine series_length _ fun i => ?_
  have he : ((Fintype.equivFin (Group z (z i))) ⟨i,rfl⟩).val < 2^b :=
    (Fin.isLt _).trans_le ((count_le z (z i)).trans hr.le)
  rw [atom_length,address,address_length he]
  omega

theorem extra_length (z : BitString r) (s : Bool) (hr : r < 2^b) :
    (encCNF (extra b z s)).length ≤ 8*b+27 := by
  unfold extra
  split
  · rw [atom_length,address_length ((count_le z _).trans_lt hr)]
    omega
  exact Nat.zero_le _

def extent (b r : ℕ) := (r+2)*(8*b+27)+30

theorem length_le (z : BitString r) (hr : r < 2^b) :
    (encCNF (lead b z)).length + (encCNF (close b z)).length ≤ extent b r := by
  rw [lead_length _ hr,close,concat,concat,concat,List.length_append,List.length_append,
    List.length_append,show (encCNF (atom 0 true)).length = 11 by rfl,
    show (encCNF (atom 1 true)).length = 19 by rfl,extent,add_mul]
  have h₁ := extra_length z false hr
  have h₂ := extra_length z true hr
  omega

def pre (b L : ℕ) (z : BitString r) :=
  let u := encCNF (lead b z)
  let v := encCNF (close b z)
  u ++ (v ++ spacer (L-(u.length+v.length)))

theorem pre_length {L : ℕ} (z : BitString r) (hr : r < 2^b) (hL : extent b r+24 ≤ L) :
    (pre b L z).length = L := by
  have hh := length_le z hr
  unfold pre
  rw [List.length_append,List.length_append,spacer_length (by omega)]
  omega

theorem pre_forced {L : ℕ} {z : BitString r} {x : Word} {w : BitString n}
    (hr : r < 2^b) (h : Relay.row n (pre b L z ++ x) w = true) : first r w = z := by
  unfold pre at h
  rw [List.append_assoc] at h
  exact force_first (address_injective z hr) h

theorem pre_semantics (b L : ℕ) (z : BitString r) (x : Word) :
    pre b L z ++ x ∈ sat.language ↔ conditioned (restriction b z) x = true := by
  unfold pre
  rw [List.append_assoc,List.append_assoc,semantics,read_prefix,read_prefix,conditioned,
    decide_eq_true_iff]
  simp only [CNF.eval_append,Bool.and_eq_true,spacer_eval,← pair_eval,and_assoc]

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
