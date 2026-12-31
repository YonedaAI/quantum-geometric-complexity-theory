module

public import QGCT.Cycles.SatCloudOuterCharge

/-!
# Reserve all short names before the long pins

The guards fix every short name to true, closing under the address
exchange. They move the witness statistic by a common fixed offset.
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

def guards (a : ℕ) := units (fun i : Fin (2^a) => i.val) (on _)

def stable (a : ℕ) (τ : ℕ → Bool) := ∀ v < 2^a, τ v = true

theorem guards_iff (a : ℕ) (τ : ℕ → Bool) :
    CNF.eval τ (guards a) = true ↔ stable a τ := by
  simp only [guards,units,eval_series,eval_atom,on]
  exact ⟨fun h v hv => h ⟨v,hv⟩,fun h i => h _ i.isLt⟩

theorem guard_length (a : ℕ) : (encCNF (guards a)).length ≤ 2^a*(8*a+11) := by
  have hb (t : ℕ) (V : Fin t → ℕ) (hV : ∀ i, V i < 2^a) :
      (encCNF (units V (on _))).length ≤ t*(8*a+11) := by
    induction t with
    | zero => simp [units,series,encCNF]
    | succ t ih =>
      have he : units V (on _) = atom (V 0) true ++ units (fun i => V i.succ) (on _) := by
        simp [units,series,on,List.ofFn_succ]
      rw [he,concat,List.length_append,atom_length,add_mul,one_mul,add_comm _ (8*a+11)]
      refine Nat.add_le_add ?_ (ih _ (fun i => hV _))
      rw [Encoding.encNat_apply,Nat.size_eq_bits_len]
      have := Nat.size_le.mpr (hV 0)
      omega
  exact hb _ _ (fun i => i.isLt)

def protectedPins (a b : ℕ) (z : BitString r) (τ : ℕ → Bool) :=
  stable a τ ∧ restriction b z τ

theorem stable_exchange {τ : ℕ → Bool} (ha : 1 ≤ a) (h : stable a τ) : stable a (τ ∘ mate) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  intro v hv
  apply h
  unfold mate
  rw [pow_succ] at hv ⊢
  split <;> omega

theorem guard_symmetry (ha : 1 ≤ a) (hab : a ≤ b) (z : BitString r) (hr : r < 2^b) :
    Symmetric (protectedPins a b z) := by
  have hu : 2^a ≤ 2^(b+1) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨⟨τ,hτ⟩,hh,he⟩ := symmetric z (by omega) hr
  refine ⟨?_,fun _ h => hh _ h.2,fun _ h => ⟨stable_exchange ha h.1,he _ h.2⟩⟩
  let σ := fun v : ℕ => if v < 2^a then true else τ v
  have hs : stable a σ := fun v hv => ite_eq_left hv
  have h₁ : 2 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha
  refine ⟨σ,hs,hs _ (by omega),hs _ (by omega),fun s v hv => ?_⟩
  exact (ite_eq_right (by unfold base;omega : ¬ base b s + v < 2^a)).trans (hτ.2.2 s v hv)

def after (a r : ℕ) (w : BitString n) : BitString r :=
  fun i => (List.ofFn w).getD (2^a+i.val) false

theorem guard_forced {z : BitString r} {w : BitString n} (hab : a ≤ b) (hr : r < 2^b)
    (h : Relay.row n (encCNF (guards a) ++ (encCNF (lead b z) ++ x)) w = true) :
    after a r w = z := by
  let τ := SAT.assignment (formula (encCNF (guards a) ++ (encCNF (lead b z) ++ x))) (List.ofFn w)
  have he : CNF.eval τ (formula (encCNF (guards a) ++ (encCNF (lead b z) ++ x))) = true := h
  rw [read_prefix,read_prefix,CNF.eval_append,CNF.eval_append,Bool.and_eq_true,
    Bool.and_eq_true,lead,units,eval_series] at he
  have ha (C D : CNF ℕ) : (C ++ D).vars = C.vars ++ D.vars := by simp [CNF.vars]
  funext i
  have hv : address b z i ∉ List.ofFn (fun i : Fin (2^a) => i.val) := by
    have hu : 2^a ≤ 2^(b+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rintro hmem
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hmem
    unfold address base at hj
    omega
  have hs : τ (address b z i) = z i := (eval_atom ..).mp (he.2.1 i)
  have hh := (List.nodup_ofFn.mpr (address_injective z hr)).idxOf_getElem i.val
    (by rw [List.length_ofFn];exact i.isLt)
  rw [List.getElem_ofFn] at hh
  unfold τ at hs
  rw [SAT.assignment,read_prefix,read_prefix,ha,ha,guards,lead,units_vars,units_vars,
    List.idxOf_append_of_notMem hv,List.length_ofFn,
    List.idxOf_append_of_mem (List.mem_ofFn.mpr ⟨i,rfl⟩),hh] at hs
  exact hs


end Marginal

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
