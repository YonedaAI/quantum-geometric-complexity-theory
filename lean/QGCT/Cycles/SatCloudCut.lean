module

public import QGCT.Cycles.SatCloudDegreeWindow
public import QGCT.Catalog.SATRank

/-!
# A common identity minor across every admissible raw split

A single prefix sign vector forces the entire two-address comparison
simultaneously over all choices of the long names and all legal cuts.
Every input realizing the minor is canonically encoded.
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

namespace Cut
open QGCT.Catalog.Split (Name number number_inj number_length reject accept)
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

def edge (k : ℕ) (i : Name d) (s : Bool) :=
  atom (number i) s ++ Control.pad (k-(8*d+19))

theorem edge_length (i : Name d) (s : Bool) (hk : 8*d+639 ≤ k) :
    (encCNF (edge k i s)).length = k := by
  rw [edge,concat,List.length_append,atom_length,number_length,Control.pad_length (by omega)]
  omega

theorem edge_eval (k : ℕ) (i : Name d) (s : Bool) (τ : ℕ → Bool) :
    CNF.eval τ (edge k i s) = true ↔ τ (number i) = s := by
  rw [edge,CNF.eval_append,Control.pad_eval,Bool.and_true,eval_atom]

def lhs (b k : ℕ) (z : BitString r) (i : Name d) :=
  encCNF (units (rangeNames b r) z) ++ encCNF (edge (k-r*(8*b+19)) i true)

def rhs (k : ℕ) (i : Name d) := encCNF (edge k i false)

theorem lhs_length (z : BitString r) (i : Name d) (hr : r ≤ 2^b)
    (hk : r*(8*b+19)+8*d+639 ≤ k) : (lhs b k z i).length = k := by
  rw [lhs,List.length_append,range_length _ hr,edge_length _ _ (by omega)]
  omega

theorem canonical (b k m : ℕ) (z : BitString r) (i j : Name d) :
    ∃ φ : CNF ℕ, encCNF φ = lhs b k z i ++ rhs m j := by
  unfold lhs rhs
  rw [← concat,← concat]
  exact ⟨_,rfl⟩

theorem table (k m : ℕ) (z : BitString r) (i j : Name d)
    (hr : r ≤ 2^b) (hd : b < d) :
    lhs b k z i ++ rhs m j ∈ sat.language ↔ i ≠ j := by
  unfold lhs rhs
  rw [List.append_assoc,← concat,semantics,read_prefix]
  have ha (φ : CNF ℕ) : formula (encCNF φ) = φ := by
    simpa [parse,frames_nil] using (read_prefix φ [])
  rw [ha]
  simp only [CNF.eval_append,Bool.and_eq_true,edge_eval,units,eval_series,eval_atom]
  constructor
  · rintro ⟨τ,_,hi,hj⟩ rfl
    exact Bool.false_ne_true (hj.symm.trans hi)
  intro h
  let V := rangeNames b r
  let τ := fun v => if h : ∃ i, V i = v then z h.choose else decide (v ≠ number j)
  have hn (l : Name d) : ¬∃ i, V i = number l := by
    have he : 2^b*2 ≤ 2^d := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) hd
    rintro ⟨i,hi⟩
    unfold V rangeNames number at hi
    omega
  refine ⟨τ,fun t => ?_,(dite_eq_right (hn i)).trans (decide_eq_true (number_inj.ne h)),
    (dite_eq_right (hn j)).trans (decide_eq_false (not_not.mpr rfl))⟩
  have ht : ∃ i, V i = V t := ⟨_,rfl⟩
  change τ (V t) = z t
  rw [show τ (V t) = z ht.choose from dite_eq_left ht]
  exact congrArg z (range_inj b r ht.choose_spec)


def truth (f : Word → Bool) (c : Bool) := {x | f x ≠ c}

theorem transfer {z : BitString r} (h : Law f n c (first r) z)
    (hr : r ≤ 2^b) (hd : b < d) (hk : r*(8*b+19)+8*d+639 ≤ k)
    (hm : 8*d+639 ≤ n-k) (i j : Name d) :
    lhs b k z i ++ rhs (n-k) j ∈ truth f c ↔ i ≠ j := by
  have hl : (lhs b k z i ++ rhs (n-k) j).length = n := by
    rw [List.length_append,lhs_length z i hr hk,rhs,edge_length _ _ hm]
    omega
  change f _ ≠ c ↔ _
  rw [← h _ hl,table k _ _ i j hr hd]
  intro w hw
  rw [lhs,List.append_assoc] at hw
  exact force_first (range_inj ..) hw

theorem identity (K : Type*) [Field K] {z : BitString r}
    (h : Law f n c (first r) z) (hr : r ≤ 2^b) (hd : b < d)
    (hk : r*(8*b+19)+8*d+639 ≤ k) (hm : 8*d+639 ≤ n-k) :
    ∃ (u : Name d → BitString k) (v : Name d → BitString (n-k)),
      (reject K (truth f c) n k).submatrix u v = 1 := by
  choose u hu using fun i : Name d =>
    QGCT.Catalog.Split.words (lhs_length z i hr hk)
  choose v hv using fun i : Name d =>
    QGCT.Catalog.Split.words (edge_length i false hm)
  refine ⟨u,v,?_⟩
  ext i j
  change (if List.ofFn (u i) ++ List.ofFn (v j) ∈ truth f c then (0:K) else 1) = _
  rw [hu,hv,show encCNF (edge (n-k) j false) = rhs (n-k) j from rfl,
    if_congr (transfer h hr hd hk hm i j) rfl rfl,Matrix.one_apply]
  split_ifs <;> simp_all

end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
