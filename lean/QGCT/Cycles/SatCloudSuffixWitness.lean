module

public import QGCT.Cycles.SatCloudSuffix

/-!
# Prefix labels precede every suffix witness occurrence

The same n-bit candidate witness forces the sign on each prefix pin.
This remains true for wholly unrelated raw suffixes. Padding names
and suffix names lie on opposite sides of the prefix name interval.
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

theorem name_bound (x : Word) {v : ℕ} (hv : v ∈ (formula x).vars) :
    8*v.size ≤ x.length :=
  (Nat.mul_le_mul_left _ (List.le_sum_of_mem (List.mem_map_of_mem hv))).trans (names x)

theorem small_name {x : Word} (hx : x.length/8 ≤ b) {v : ℕ}
    (hv : v ∈ (formula x).vars) : v < 2^b :=
  Nat.size_le.mp ((Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
    (by rw [mul_comm];exact name_bound x hv) |>.trans hx)

theorem pin_occurs (b : ℕ) (z : BitString r) (i : Fin r) :
    2^b+i.val ∈ (pins b z).vars := by
  rw [CNF.vars,pins,series]
  exact List.mem_map.mpr ⟨(2^b+i.val,z i),List.mem_flatten.mpr
    ⟨[(2^b+i.val,z i)],List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,
      List.mem_cons_self⟩,List.mem_cons_self⟩,rfl⟩

theorem prefix_entry (z : BitString r) (i : Fin r) (b : ℕ)
    (x : Word) (w : BitString n)
    (h : Relay.row n (encCNF (pins b z) ++ x) w = true) :
    (List.ofFn w).getD ((pins b z).vars.idxOf (2^b+i.val)) false = z i := by
  let τ := SAT.assignment (formula (encCNF (pins b z) ++ x)) (List.ofFn w)
  have he : CNF.eval τ (formula (encCNF (pins b z) ++ x)) = true := h
  rw [read_prefix,CNF.eval_append,Bool.and_eq_true,pins,eval_series] at he
  have hs : τ (2^b+i.val) = z i := (eval_atom ..).mp (he.1 i)
  have ha (C D : CNF ℕ) : (C ++ D).vars = C.vars ++ D.vars := by simp [CNF.vars]
  unfold τ at hs
  rw [SAT.assignment,read_prefix,ha,
    List.idxOf_append_of_mem (pin_occurs b z i)] at hs
  exact hs

theorem prefix_disjoint {x y : Word} {z u : BitString r} {w : BitString n}
    (h₁ : Relay.row n (encCNF (pins b z) ++ x) w = true)
    (h₂ : Relay.row n (encCNF (pins b u) ++ y) w = true) : z = u := by
  have hs : (pins b z).vars = (pins b u).vars := series_vars (fun _ => rfl)
  funext i
  rw [← prefix_entry z i _ _ _ h₁,← prefix_entry u i _ _ _ h₂,hs]

def highPad (b p q : ℕ) :=
  series (fun _ : Fin p => atom (2^(b+1)) true) ++ atom (2^(b+2+q)) true

def paddingSize (b p q : ℕ) := p*(8*b+27) + (8*b+35+8*q)

theorem power_length (u : ℕ) : (encNat (2^u)).length = u+1 := by
  have h := QGCT.Catalog.Split.number_length (d := u) ⟨0,by positivity⟩
  simpa only [QGCT.Catalog.Split.number,Nat.add_zero] using h

theorem padding_length (b p q : ℕ) :
    (encCNF (highPad b p q)).length = paddingSize b p q := by
  rw [highPad,concat,List.length_append,
    series_length _ (r := 8*b+27) (fun _ => by rw [atom_length,power_length];omega),
    atom_length,power_length,paddingSize]
  omega

theorem suffix_truth (z : BitString r) (p q : ℕ) (x : Word)
    (hb : x.length/8 ≤ b) (hr : r ≤ 2^b) :
    encCNF (pins b z) ++ encCNF (highPad b p q) ++ x ∈ sat.language ↔ x ∈ sat.language := by
  rw [semantics,semantics,List.append_assoc,read_prefix,read_prefix]
  simp only [CNF.eval_append,Bool.and_eq_true_iff,pins,eval_series,eval_atom,
    highPad]
  constructor
  · rintro ⟨τ,_,_,h⟩
    exact ⟨τ,h⟩
  rintro ⟨τ,h⟩
  let σ := fun v : ℕ => if v < 2^b then τ v
    else if i : v-2^b < r then z ⟨v-2^b,i⟩ else true
  have hs (v : ℕ) (hv : 2^(b+1) ≤ v) : σ v = true := by
    rw [pow_succ] at hv
    simp [σ,show ¬ v < 2^b by omega,show ¬ v-2^b < r by omega]
  refine ⟨σ,fun i => ?_,⟨fun _ => hs _ le_rfl,hs _
    (Nat.pow_le_pow_right (by decide) (by omega))⟩,?_⟩
  · simp [σ]
  exact (CNF.eval_congr (σ := σ) (fun _ hv =>
    ite_eq_left (small_name hb hv))).trans h


end Suffix

end CloudGeometry

end QGCT.Cycles
