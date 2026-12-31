module

public import QGCT.Cycles.SatCloudBorder

/-!
# Disjoint intervals of pinned names

An arbitrary suffix can touch at most its length divided by 8(b+1)
intervals using addresses of b+1 bits. The bound holds pointwise on
every raw string.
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

def block (b r : ℕ) (j : Fin q) : Fin r → ℕ := fun i => 2^b + (j.val*r+i.val)

theorem block_inj (b r : ℕ) (j : Fin q) : Function.Injective (block b r j) := by
  intro i k h
  exact Fin.ext (Nat.add_left_cancel (Nat.add_left_cancel h))

theorem block_lt {j l : Fin q} (h : j < l) (i k : Fin r) :
    block b r j i < block b r l k := by
  have ht := Nat.mul_le_mul_right r (show j.val+1 ≤ l.val from h)
  rw [add_mul,one_mul] at ht
  unfold block
  omega

theorem block_disjoint {j l : Fin q} {i k : Fin r}
    (h : block b r j i = block b r l k) : j = l := by
  rcases lt_trichotomy j l with hl|he|hg
  · exact False.elim ((block_lt hl i k).ne h)
  · exact he
  exact False.elim ((block_lt hg k i).ne h.symm)

theorem block_length (z : BitString r) (j : Fin q) (hr : q*r ≤ 2^b) :
    (encCNF (units (block b r j) z)).length = r*(8*b+19) := by
  refine series_length _ (fun i => ?_)
  have ht := Nat.mul_le_mul_right r j.isLt
  rw [Nat.succ_mul] at ht
  have he : (encNat (block b r j i)).length = b+1 :=
    QGCT.Catalog.Split.number_length (d := b) ⟨j.val*r+i.val,by omega⟩
  rw [atom_length,he]
  omega

def collisions (b r q : ℕ) (x : Word) :=
  univ.filter fun j : Fin q => ∃ i, block b r j i ∈ (formula x).vars

theorem collision_bound (b r q : ℕ) (x : Word) :
    scale b * (collisions b r q x).card ≤ x.length := by
  let S := collisions b r q x
  let V := (formula x).vars.filter fun i => decide (2^b ≤ i)
  have hv (j : S) : ∃ i, block b r j.val i ∈ (formula x).vars := (mem_filter.mp j.property).2
  choose i hi using hv
  let addr (j : S) : V.toFinset := ⟨block b r j.val (i j),
    List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hi j,decide_eq_true (Nat.le_add_right ..)⟩)⟩
  have hf : Function.Injective addr := fun j l h =>
    Subtype.ext (block_disjoint (congrArg Subtype.val h))
  have hs : S.card ≤ V.toFinset.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective addr hf
  refine (Nat.mul_le_mul_left (scale b) (hs.trans V.toFinset_card_le)).trans ?_
  rw [scale,mul_assoc]
  exact (Nat.mul_le_mul_left 8 (large_names b (formula x).vars)).trans (names x)

def trials (b n : ℕ) (z : BitString r) (j : Fin q) (s : ℕ) :=
  insert n (block b r j) z s

theorem trials_length (z : BitString r) (j : Fin q)
    (hr : q*r ≤ 2^b) (hn : m + border b r ≤ n) :
    (trials b n z j m).length + m = n :=
  insert_length _ _ _ (by rw [block_length z j hr]; unfold border at hn;omega)

theorem trials_sound (z : BitString r) (j : Fin q) (x : Word)
    (h : trials b n z j x.length ++ x ∈ sat.language) : x ∈ sat.language := by
  obtain ⟨τ,hτ⟩ := (semantics _).mp ((insert_truth ..).mp h)
  rw [read_prefix,CNF.eval_append,Bool.and_eq_true] at hτ
  exact (semantics _).mpr ⟨τ,hτ.2⟩

theorem trials_fresh (z : BitString r) {j : Fin q} (x : Word)
    (hj : j ∉ collisions b r q x) :
    (trials b n z j x.length ++ x ∈ sat.language ↔ x ∈ sat.language) := by
  rw [trials,insert_truth,fresh_units (block_inj _ _ _)]
  exact fun i hi => hj (mem_filter.mpr ⟨mem_univ _,i,hi⟩)

end Suffix

end CloudGeometry

end QGCT.Cycles
