module

public import QGCT.Cycles.SatCloudControl

/-!
# Same-color pairs with a common raw input and one common edit

The two sides are injective, positives have disjoint witness supports,
and a canonical suffix gives two canonical formulas.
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

namespace Control

structure Pairs (f : Word → Bool) (n k t : ℕ) (x : Word) where
  words : Fin t → Bool → Word
  fixed : ∀ i, ∃ A B : Word, A.length = k ∧ ∀ d, words i d = A ++ d :: (B ++ x)
  lengths : ∀ i d, (words i d).length = n
  light : ∀ i, words i false ∈ sat.language
  dark : ∀ i, words i true ∉ sat.language
  color : Bool
  common : ∀ i d, f (words i d) = color
  disjoint : ∀ i j w, Relay.row n (words i false) w = true →
    Relay.row n (words j false) w = true → i = j
  valid : Canonical x → ∀ i d, Canonical (words i d)

variable {x : Word}

theorem Pairs.switch (P : Pairs f n k t x) (i) (d : Bool) :
    toggle (P.words i d) k = P.words i (!d) := by
  obtain ⟨A,B,hA,hB⟩ := P.fixed i
  rw [hB d,hB (!d),← hA,← Nat.add_zero A.length,toggle_append]
  rfl

theorem Pairs.injective (P : Pairs f n k t x) (d : Bool) :
    Function.Injective fun i => P.words i d := by
  intro i j h
  change P.words i d = P.words j d at h
  have ht : P.words i false = P.words j false := by
    cases d
    · exact h
    rw [← show toggle (P.words i true) k = P.words i false from P.switch i true,
      ← show toggle (P.words j true) k = P.words j false from P.switch j true,h]
  obtain ⟨w,hw⟩ := (row_iff (P.lengths i false)).mp (P.light i)
  exact P.disjoint i j w hw (by rwa [← ht])

def Pairs.cloud (P : Pairs f n k t x) (ht : 0 < t) : Cloud f n t where
  base := P.words ⟨0,ht⟩ true
  sample i := P.words i false
  base_length := P.lengths _ _
  sample_length i := P.lengths i _
  dark := P.dark _
  light := P.light
  same i := (P.common i false).trans (P.common _ _).symm
  orthogonal := P.disjoint

def Pairs.matched (P : Pairs f n k t x) (hx : Canonical x) : Matched f n t where
  color := P.color
  yes i := P.words i false
  no i := P.words i true
  yes_inj := P.injective false
  no_inj := P.injective true
  yes_length i := P.lengths i _
  no_length i := P.lengths i _
  formulas i := ⟨P.valid hx i false,P.valid hx i true⟩
  positive := P.light
  negative := P.dark
  common i := ⟨P.common i _,P.common i _⟩
  edge i := by
    obtain ⟨A,B,_,he⟩ := P.fixed i
    exact ⟨A,B ++ x,false,he _,he _⟩
  disjoint := P.disjoint

def same (f : Word → Bool) (b n r : ℕ) (j : Fin q) (x : Word) :=
  univ.filter fun z : BitString r => f (label b n j z false x) = f (label b n j z true x)

theorem pairs_of_signs {S : Finset (BitString r)} {j : Fin q} {c : Bool}
    (hb : q*(r+1) ≤ 2^b) (hn : x.length + reserve b r ≤ n)
    (hj : j ∉ collisions b (r+1) q x) (hx : x ∈ sat.language)
    (hs : S ⊆ same f b n r j x) (hc : ∀ z ∈ S, f (label b n j z false x) = c) :
    Nonempty (Pairs f n (offset b r) S.card x) := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let z := fun i => (e i).val
  have hi : Function.Injective z := fun _ _ he => e.injective (Subtype.ext he)
  refine ⟨⟨fun i d => label b n j (z i) d x,fun i => location n j _ x hb,
    fun i d => label_length j _ d x hb hn,fun i => (label_yes _ hj).mpr hx,
    fun i => label_no _ _ _ _ _,c,?_,?_,?_⟩⟩
  · intro i d
    have he := hc _ (e i).property
    cases d
    · exact he
    exact (mem_filter.mp (hs (e i).property)).2.symm.trans he
  · intro i l w h₁ h₂
    exact hi (ctrl_disjoint (block_inj ..) (block_inj ..) h₁ h₂)
  exact fun hh i d => canonical _ _ _ _ hh

theorem many_pairs {j : Fin q} {M : ℕ}
    (hb : q*(r+1) ≤ 2^b) (hn : x.length + reserve b r ≤ n)
    (hj : j ∉ collisions b (r+1) q x) (hx : x ∈ sat.language)
    (hs : 2*M < (same f b n r j x).card) :
    ∃ t > M, Nonempty (Pairs f n (offset b r) t x) := by
  let S := same f b n r j x
  have hh : ∃ c : Bool, M < (S.filter fun z => f (label b n j z false x) = c).card := by
    have ht := card_filter_add_card_filter_not (s := S)
      (fun z => f (label b n j z false x) = true)
    simp only [Bool.not_eq_true] at ht
    change 2*M < S.card at hs
    by_contra! he
    have := he true
    have := he false
    omega
  obtain ⟨c,hc⟩ := hh
  exact ⟨_,hc,pairs_of_signs hb hn hj hx (filter_subset ..)
    (fun _ hv => (mem_filter.mp hv).2)⟩

end Control

end Suffix

end CloudGeometry

end QGCT.Cycles
