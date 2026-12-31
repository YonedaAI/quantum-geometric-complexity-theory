module

public import QGCT.Masking.QueryPairsSpanning

/-!
# Selecting one member of every translated pair

On k disjoint pairs prescribe independent binary labels by a table
supported on at most k addresses and its translate. The resulting
product of signs is independent of which representative is chosen.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.Pairs

open Witness Fingerprint Leading

variable {n k : ℕ} {a : BitString n} {x : Tuple n k}

def choices (a : BitString n) (x : Tuple n k) (e : BitString k) :=
  univ.image (move a e x)

theorem Separated.inj {a : BitString n} {x : Tuple n k} (h : Separated a x) :
    Function.Injective x := by
  have hh := h.unique (origin k)
  rwa [move_none] at hh

theorem Separated.choose_inj (h : Separated a x) : Function.Injective (choices a x) := by
  intro u v he
  funext i
  have hm : Pairs.move a u x i ∈ choices a x v := he ▸ mem_image_of_mem _ (mem_univ i)
  obtain ⟨j,_,hj⟩ := mem_image.mp hm
  have hh := h (show pair a x (j,v j) = pair a x (i,u i) from hj)
  obtain ⟨rfl,he'⟩ := Prod.mk.inj hh
  exact he'.symm

theorem Separated.cover (h : Separated a x) {S : Finset (BitString n)} (hs : #S ≤ k)
    (hc : ∀ i, ∃ b, pair a x (i,b) ∈ S) : S ∈ univ.image (choices a x) := by
  choose e he using hc
  refine mem_image.mpr ⟨e,mem_univ _,eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact he i
  rwa [choices,card_image_of_injective _ (h.unique e),card_univ,Fintype.card_fin]

def paint (x : Tuple n k) (b : BitString k) :=
  Entropy.table ((univ.filter fun i => b i).image x)

theorem painted (x : Tuple n k) (b : BitString k) (y : BitString n) :
    paint x b y = true ↔ ∃ i, b i = true ∧ x i = y := by simp [paint,Entropy.table]

theorem painted_small {s : ℕ} (hs : Sparse n s k) (x : Tuple n k) (b : BitString k) :
    paint x b ∈ Table.circuits n s := by
  apply (Table.in_circuits _).mpr
  exact hs _ (card_image_le.trans ((card_filter_le ..).trans_eq (by simp)))

theorem Separated.color (h : Separated a x) (b : BitString k) (i : Fin k) (v : Bool) :
    paint x b (pair a x (i,v)) = if v then false else b i := by
  apply Bool.eq_iff_iff.mpr
  rw [painted]
  constructor
  · rintro ⟨j,hj,he⟩
    have hh := h (show pair a x (j,false) = pair a x (i,v) from he)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    exact hj
  cases v
  · exact fun hi => ⟨i,hi,rfl⟩
  simp

def difference (f : BooleanFunction n) (a : BitString n) : BooleanFunction n :=
  fun y => f y ^^ f (shift a y)

theorem shift_pair (a : BitString n) (x : Tuple n k) (i : Fin k) (v : Bool) :
    shift a (pair a x (i,v)) = pair a x (i,!v) := by cases v <;> simp [pair]

theorem Separated.difference (h : Separated a x) (b e : BitString k) (i : Fin k) :
    Pairs.difference (paint x b) a (Pairs.move a e x i) = b i := by
  rw [Pairs.difference,Pairs.move,shift_pair,h.color,h.color]
  cases e i <;> simp

def weight (b : BitString k) := ∏ i, phaseSign (b i)

theorem weight_sq (b : BitString k) : weight b^2 = 1 := by
  rw [weight,← prod_pow]
  exact prod_eq_one (fun _ _ => phaseSign_sq _)

theorem Separated.trace (h : Separated a x) (b e : BitString k) :
    character (Pairs.difference (paint x b) a) (choices a x e) = weight b := by
  rw [character,QGCT.Langlands.Arithmetic.walsh,choices,prod_image (h.unique e).injOn]
  exact prod_congr rfl fun i _ => congrArg phaseSign (h.difference b e i)

end Coherent.Pairs

end QGCT.Masking
