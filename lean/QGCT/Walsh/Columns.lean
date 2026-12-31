module

public import QGCT.Walsh.Panel
public import QGCT.Joint.Obstruction

/-!
# A whole column must be right unless it pays for an orthogonal verifier support
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Walsh

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry (panel panel_truth panel_length panel_decode series_vars panel_read)
open QGCT.Swap (resources)
open Matrix
variable {d n p q t r : ℕ} {f : Word → Bool}

open QGCT.Cycles.CloudGeometry (NegativeColor Separated)

def errors (f : Word → Bool) (d p q : ℕ) (c : Bool) :=
  univ.filter fun y : BitString d => ∃ (b : Bool) (x : BitString d),
    test p q b x y ∈ sat.language ∧ f (test p q b x y) = c

def Uniform (f : Word → Bool) (n : ℕ) (c : Bool) :=
  ∀ z : Word, z.length = n → z ∉ sat.language → f z = c

theorem on_column {c : Bool} (hc : Uniform f (width d p q) c)
    {y : BitString d} (hy : y ∉ errors f d p q c) (b : Bool) (x : BitString d) :
    f (test p q b x y) = (c ^^ (b ^^ (x ⬝ᵥ y))) := by
  by_cases hp : test p q b x y ∈ sat.language
  · have hne : f (test p q b x y) ≠ c :=
      fun he => hy (mem_filter.mpr ⟨mem_univ _,b,x,hp,he⟩)
    rw [(value ..).mp hp]
    simpa using Bool.eq_not_of_ne hne
  rw [hc _ (size ..) hp,Bool.eq_false_iff.mpr (mt (value ..).mpr hp)]
  simp

theorem pack {c : Bool} (hc : NegativeColor f (width d p q) c) :
    Nonempty (Cloud f (width d p q) (errors f d p q c).card) := by
  obtain ⟨z,hz,hn,hc⟩ := hc
  let S := errors f d p q c
  let I := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  choose a x h using fun i => (mem_filter.mp (I i).property).2
  refine ⟨z,fun i => test p q (a i) (x i) (I i).val,hz,fun _ => size ..,hn,
    fun i => (h i).1,fun i => (h i).2.trans hc.symm,?_⟩
  exact fun _ _ _ hu hv => I.injective (Subtype.ext (exclusive hu hv))

theorem crossing (f : Word → Bool) (d p q : ℕ) :
    (∃ c, Uniform f (width d p q) c ∧
      Nonempty (Cloud f (width d p q) (errors f d p q c).card)) ∨
    ∃ m, 2^d ≤ 2*m ∧ Nonempty (Cloud f (width d p q) m) := by
  let c := f (test p q false 0 (0 : BitString d))
  have hc : NegativeColor f (width d p q) c := ⟨_,size ..,minus _,rfl⟩
  by_cases he : Uniform f (width d p q) c
  · exact .inl ⟨_,he,pack hc⟩
  right
  unfold Uniform at he
  push Not at he
  obtain ⟨z,hz,hn,hne⟩ := he
  have hd : NegativeColor f (width d p q) (!c) := ⟨_,hz,hn,Bool.eq_not_of_ne hne⟩
  let Y (y : BitString d) := test p q true 0 y
  have hs : Separated Y (width d p q) :=
    ⟨fun _ => size ..,plus,fun _ _ _ hu hv => exclusive hu hv⟩
  have ha := hs.class_cloud hc
  have hb := hs.class_cloud hd
  have ht := QGCT.Cycles.CloudGeometry.class_total f Y c
  simp only [BitString,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at ht
  by_cases hh : 2^d ≤ 2*(QGCT.Cycles.CloudGeometry.classSet f Y c).card
  · exact ⟨_,hh,ha⟩
  exact ⟨_,by omega,hb⟩

theorem cap (h : resources f n t) (C : Cloud f n r) : r ≤ 36*t^2 := by
  obtain ⟨Z,inst,D,ht,hs⟩ := h (f C.base)
  exact (C.energy D hs).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))

theorem forced (h : resources f (width d p q) t) (ht : 72*t^2 < 2^d) :
    ∃ c, Uniform f (width d p q) c ∧ (errors f d p q c).card ≤ 36*t^2 := by
  rcases crossing f d p q with ⟨c,hc,⟨C⟩⟩|⟨m,hm,⟨C⟩⟩
  · exact ⟨c,hc,cap h C⟩
  have := cap h C
  omega
end QGCT.Walsh
