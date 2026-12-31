module

public import QGCT.Cycles.SatCloudGuardField

/-!
# Combining the terminal coefficient with guarded address variations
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

namespace Marginal
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

variable {A : Type*} [AddCommGroup A] {φ : Bool → A}

def guarded (a b L : ℕ) (z : BitString r) := encCNF (guards a) ++ pre b L z

theorem guarded_semantics (a b L : ℕ) (z : BitString r) (x : Word) :
    guarded a b L z ++ x ∈ sat.language ↔ conditioned (protectedPins a b z) x = true := by
  unfold guarded pre
  rw [List.append_assoc,List.append_assoc,List.append_assoc,semantics,
    read_prefix,read_prefix,read_prefix,conditioned,decide_eq_true_iff]
  simp only [CNF.eval_append,Bool.and_eq_true,spacer_eval,protectedPins,guards_iff,
    ← pair_eval,and_assoc]

set_option maxHeartbeats 500000 in
theorem guarded_charge (z : BitString r) (hab : a ≤ b) (hr : r < 2^b)
    (hf : OddFaithful φ) (hl : Low n k (φ ∘ f)) (hm : 1 ≤ m)
    (hp : (guarded a b L z).length+m = n)
    (ho : total m (fun y => f (guarded a b L z ++ y)) = 1) (hc : Unified f n c) :
    r*(5*a)+m ≤ k := by
  let S := encCNF (close b z)
  let R := S ++ spacer (L-((encCNF (lead b z)).length+S.length))
  refine charge hf hl hm hp ho hc (fun j hj => ?_)
  let F (u : BitString (j+1)) := encCNF (guards a) ++ (rowPins u a 0 (address b z) z ++ R)
  refine ⟨F,append_layout (constant_layout _ _) (append_layout (row_layout j a 0 (address b z) z)
    (constant_layout R j) (fun u => row_length u a 0 (address b z) z)) (fun _ => rfl),fun u => ?_,?_,?_⟩
  · change (encCNF (guards a) ++ (rowPins u a 0 (address b z) z ++ R)).length =
      (encCNF (guards a) ++ (encCNF (lead b z) ++ R)).length
    simp only [List.length_append,row_length,lead]
  · unfold F
    rw [row_on]
    rfl
  intro u hu y _ he
  obtain ⟨τ,hτ⟩ := (semantics _).mp he
  unfold F at hτ
  rw [List.append_assoc,List.append_assoc,read_prefix,CNF.eval_append,
    Bool.and_eq_true,guards_iff] at hτ
  have hV (i : Fin r) : a ≤ (encNat (address b z i)).length := by
    have hw : ((Fintype.equivFin (Group z (z i))) ⟨i,rfl⟩).val < 2^b :=
      (Fin.isLt _).trans_le ((count_le z _).trans hr.le)
    rw [address,address_length hw]
    omega
  have ht := row_forced hτ.1 hV hτ.2
  apply hu
  funext i
  have hi := ht i.val (Nat.zero_le _) (by omega)
  simpa only [switches,dite_eq_left i.isLt,on] using hi

def reserve (a b r : ℕ) := 2^a*(8*a+11)+margin b r

theorem guarded_order (hf : OddFaithful φ) (hl : Low n k (φ ∘ f)) (h : Cap f n M)
    (ha : 1 ≤ a) (hab : a ≤ b) (hr : r < 2^b)
    (hs : M < 2^r) (hn : reserve a b r+1 ≤ n) :
    n+r*(5*a) ≤ k+reserve a b r := by
  have hg := guard_length a
  have he : (r+1)*(8*b+19)+24 ≤ n := by
    unfold reserve margin extent at hn
    nlinarith only [hn,Nat.zero_le (2^a*(8*a+11)),Nat.zero_le b,Nat.zero_le r]
  have hc := (h.uniform_first hr he hs).1
  obtain ⟨z,hz⟩ := h.law (by omega) hc (after a r) (by simpa [BitString] using hs)
  unfold reserve margin at hn ⊢
  let N := n-((encCNF (guards a)).length+extent b r+24)
  obtain ⟨m,hm,hm',hm'',he'⟩ := symmetric_window N (by unfold N;omega)
  let L := n-((encCNF (guards a)).length+m)
  have hp : (guarded a b L z).length+m = n := by
    unfold N at hm'
    rw [guarded,List.length_append,pre_length _ hr (by unfold L;omega)]
    unfold L
    omega
  have ho : total m (fun y => f (guarded a b L z ++ y)) = 1 := by
    refine Eq.trans (raw_total (c := f (blank n)) (g := conditioned (protectedPins a b z)) hm ?_)
      (he' _ (guard_symmetry ha hab z hr))
    intro y hy
    rw [← guarded_semantics (L := L)]
    refine hz _ (by rw [List.length_append,hy,hp]) (fun w hw => ?_)
    unfold guarded pre at hw
    rw [List.append_assoc,List.append_assoc] at hw
    exact guard_forced hab hr hw
  have hh := guarded_charge z hab hr hf hl hm hp ho hc
  unfold N at hm''
  omega


end Marginal

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
