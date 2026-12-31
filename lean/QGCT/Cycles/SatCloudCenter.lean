module

public import QGCT.Cycles.SatCloudLineLimit

/-!
# Pinned comparison with a single fixed middle word

An arbitrary cut may run inside the pin block. This allows the total
address length to follow twice the shorter side until the split comes
within half the pin overhead of the center.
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

namespace Center
open Line
variable {K : Type*} [Field K] {φ : Bool → K} {η : Rate}


def tail (r : ℕ) (w : BitString n) : BitString r :=
  fun i => first (r+1) w i.succ

def address (i : Name d) (e : Bool) := encCNF (atom (number i) e)

theorem address_length (i : Name d) (e : Bool) :
    (address i e).length = 8*d+19 := by
  rw [address,atom_length,number_length]
  omega

theorem range_ne (hr : r ≤ 2^b) (hd : b ≠ d) (i : Name d) (j : Fin r) :
    number i ≠ rangeNames b r j := by
  unfold number rangeNames
  rcases hd.lt_or_gt with h|h
  · have he : 2^b*2 ≤ 2^d := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) h
    omega
  have he : 2^d*2 ≤ 2^b := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) h
  omega

theorem pins_inj (hr : r ≤ 2^b) (hd : b ≠ d) (i : Name d) :
    Function.Injective (Fin.cons (number i) (rangeNames b r)) := by
  intro u v
  cases u using Fin.cases <;> cases v using Fin.cases <;>
    simp only [Fin.cons_zero,Fin.cons_succ]
  · exact fun _ => trivial
  · exact fun h => (range_ne hr hd i _ h).elim
  · exact fun h => (range_ne hr hd i _ h.symm).elim
  exact fun h => congrArg Fin.succ (range_inj b r h)

theorem force {w : BitString n} {z : BitString r} {u : Word} (hr : r ≤ 2^b) (hd : b ≠ d)
    (i : Name d) (hw : Relay.row n (address i true ++ encCNF (units (rangeNames b r) z) ++ u) w = true) :
    tail r w = z := by
  let V : Fin (r+1) → ℕ := Fin.cons (number i) (rangeNames b r)
  let Z : BitString (r+1) := Fin.cons true z
  have he : units V Z = atom (number i) true ++ units (rangeNames b r) z := by
    simp [V,Z,units,series,List.ofFn_succ]
  rw [address,← concat,← he] at hw
  have hs := force_first (pins_inj hr hd i) hw
  funext j
  exact (congrFun hs j.succ).trans (by simp [Z])

def middle (b l : ℕ) (z : BitString r) :=
  encCNF (units (rangeNames b r) z) ++ encCNF (Control.pad l)

theorem middle_length (hr : r ≤ 2^b) (hl : 620 ≤ L) (z : BitString r) :
    (middle b L z).length = r*(8*b+19)+L := by
  rw [middle,List.length_append,range_length z hr,Control.pad_length hl]


theorem comparison (hr : r ≤ 2^b) (hd : b ≠ d) (z : BitString r) (i j : Name d) :
    address i true ++ middle b L z ++ address j false ∈ sat.language ↔ i ≠ j := by
  have ha (φ : CNF ℕ) : formula (encCNF φ) = φ := by
    simpa [parse,frames_nil] using (read_prefix φ [])
  rw [middle,address,address,← concat,← concat,← concat,semantics,ha]
  simp only [CNF.eval_append,Bool.and_eq_true,Control.pad_eval,and_true,units,eval_series,eval_atom]
  constructor
  · rintro ⟨τ,⟨hi,_⟩,hj⟩ rfl
    exact Bool.false_ne_true (hj.symm.trans hi)
  intro h
  let V := rangeNames b r
  let τ := fun v => if h : ∃ i, V i = v then z h.choose else decide (v ≠ number j)
  have hn (l : Name d) : ¬∃ i, V i = number l := by
    rintro ⟨i,hi⟩
    exact range_ne hr hd l i hi.symm
  refine ⟨τ,⟨(dite_eq_right (hn i)).trans (decide_eq_true (number_inj.ne h)),fun t => ?_⟩,
    (dite_eq_right (hn j)).trans (decide_eq_false (not_not.mpr rfl))⟩
  have ht : ∃ i, V i = V t := ⟨_,rfl⟩
  change τ (V t) = z t
  rw [show τ (V t) = z ht.choose from dite_eq_left ht]
  exact congrArg z (range_inj b r ht.choose_spec)

theorem transfer {z : BitString r} (h : Law f n c (tail r) z) (hr : r ≤ 2^b) (hd : b ≠ d)
    (hl : 620 ≤ L) (he : 2*(8*d+19) + r*(8*b+19) + L = n) (i j : Name d) :
    address i true ++ middle b L z ++ address j false ∈ truth f c ↔ i ≠ j := by
  have hx : (address i true ++ middle b L z ++ address j false).length = n := by
    simp only [List.length_append,middle_length hr hl,address_length]
    omega
  change f _ ≠ c ↔ _
  rw [← h _ hx,comparison hr hd]
  intro w hw
  rw [middle,← List.append_assoc, List.append_assoc _ (encCNF (Control.pad L))] at hw
  exact force hr hd i hw

theorem splice {I J : Type} (l : I → Word) (r : J → Word) (z : Word)
    (hl : ∀ i, (l i).length = a) (hr : ∀ j, (r j).length = b)
    (he : a+z.length+b = n) (ha : a ≤ k) (hb : b ≤ n-k) (hk : k ≤ n) :
    ∃ (u : I → BitString k) (v : J → BitString (n-k)),
      ∀ i j, List.ofFn (u i) ++ List.ofFn (v j) = l i ++ z ++ r j := by
  have h₁ (i : I) : (l i ++ z.take (k-a)).length = k := by
    rw [List.length_append,hl,List.length_take]
    omega
  have h₂ (j : J) : (z.drop (k-a) ++ r j).length = n-k := by
    rw [List.length_append,hr,List.length_drop]
    omega
  choose u hu using fun i => QGCT.Catalog.Split.words (h₁ i)
  choose v hv using fun j => QGCT.Catalog.Split.words (h₂ j)
  refine ⟨u,v,fun i j => ?_⟩
  rw [hu,hv,← List.append_assoc _ _ (r j),List.append_assoc (l i),List.take_append_drop]

theorem identity (K : Type*) [Field K] {z : BitString r}
    (h : Law f n c (tail r) z) (hr : r ≤ 2^b) (hd : b ≠ d)
    (hut : 8*d+19 ≤ depth n k)
    (hn : 2*(8*d+19) + r*(8*b+19) + 620 ≤ n) :
    ∃ (u : Name d → BitString k) (v : Name d → BitString (n-k)),
      (reject K (truth f c) n k).submatrix u v = 1 := by
  let L := n-(2*(8*d+19) + r*(8*b+19))
  have hl : 620 ≤ L := by unfold L;omega
  have he : 2*(8*d+19) + r*(8*b+19) + L = n := by unfold L;omega
  unfold depth at hut
  obtain ⟨u,v,he'⟩ := splice (n := n) (fun i : Name d => address i true)
    (fun j : Name d => address j false) (middle b L z) (fun i => address_length i _)
    (fun j => address_length j _) (by rw [middle_length hr hl];omega)
    (k := k) (by omega) (by omega) (by omega)
  refine ⟨u,v,?_⟩
  ext i j
  change (if List.ofFn (u i) ++ List.ofFn (v j) ∈ truth f c then (0:K) else 1) = _
  rw [he',if_congr (transfer h hr hd hl he i j) rfl rfl,Matrix.one_apply]
  split_ifs <;> simp_all

end Center

end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
