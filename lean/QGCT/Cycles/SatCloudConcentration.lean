module

public import QGCT.Cycles.SatCloudPacking

/-!
# Concentration of every successful classical bit

A polynomial-query relay would force one color on the entire negative
slice and the opposite color on all but polynomially many packed rows.
Every such row realizes a high-order conjunction under switching.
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


variable {I : Type} {Y : I → Word} {b t : ℕ} {c : Bool}

structure Separated (Y : I → Word) (n : ℕ) : Prop where
  lengths : ∀ i, (Y i).length = n
  positive : ∀ i, Y i ∈ sat.language
  disjoint : ∀ i j w, row n (Y i) w = true → row n (Y j) w = true → i = j

theorem separated_packed (hb : 1 ≤ b) (ht : t ≤ 2^b) :
    Separated (fun u : BitString t => packed b p q u) (span b t p q) :=
  ⟨fun u => packed_length u ht,fun u => packed_yes u hb,
    fun _ _ _ hu hv => packed_disjoint hu hv⟩

theorem Separated.cloud (h : Separated Y n) (hc : NegativeColor f n c)
    (e : Fin r ↪ I) (he : ∀ i, f (Y (e i)) = c) :
    Nonempty (Cloud f n r) := by
  obtain ⟨z,hz,hd,hf⟩ := hc
  exact ⟨⟨z,Y ∘ e,hz,fun _ => h.lengths _,hd,fun _ => h.positive _,
    fun i => (he i).trans hf.symm,fun _ _ _ ha hb =>
      e.injective (h.disjoint _ _ _ ha hb)⟩⟩

theorem Separated.mono_cloud {Y : BitString (t+1) → Word} (h : Separated Y n)
    (hc : ∀ i, NegativeColor f n (f (Y i))) :
    Nonempty (Cloud f n (2^t)) := by
  obtain ⟨b,e,he⟩ := monochromatic (f ∘ Y)
  let i : Fin (2^t) := ⟨0,by positivity⟩
  exact h.cloud (c := b) (by rw [← he i]; exact hc _) e he

def classSet [Fintype I] (f : Word → Bool) (Y : I → Word) (c : Bool) :=
  univ.filter fun i => f (Y i) = c

theorem class_total [Fintype I] (f : Word → Bool) (Y : I → Word) (c : Bool) :
    (classSet f Y c).card + (classSet f Y (!c)).card = Fintype.card I := by
  have ho (i : I) : f (Y i) = (!c) ↔ f (Y i) ≠ c := by
    cases f (Y i) <;> cases c <;> decide
  simpa only [classSet,ho,card_univ] using
    card_filter_add_card_filter_not (s := univ) (fun i => f (Y i) = c)

theorem Separated.class_cloud [Fintype I] (h : Separated Y n)
    (hc : NegativeColor f n c) :
    Nonempty (Cloud f n (classSet f Y c).card) := by
  let S := classSet f Y c
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  exact h.cloud hc ⟨fun i => (e i).val,fun _ _ he => e.injective (Subtype.ext he)⟩
    (fun i => (mem_filter.mp (e i).property).2)

theorem Separated.concentration [Fintype I] (h : Separated Y n)
    (ha : Assisted f d) (hn : 1 ≤ n) (hh : 2*(36*(n+1)^(d*2)) < Fintype.card I) :
    ∃ b : Bool, (∀ y : Word, y.length = n → y ∉ sat.language → f y = b) ∧
      (classSet f Y b).card ≤ 36*(n+1)^(d*2) := by
  let z : Word := false :: List.replicate (n-1) false
  have hz : z.length = n := by simp [z];omega
  obtain ⟨C⟩ := h.class_cloud (f := f) (c := f z) ⟨z,hz,starts_dark _,rfl⟩
  have h₁ := C.bound ha
  refine ⟨f z,fun y hy hd => ?_,h₁⟩
  by_contra he
  obtain ⟨D⟩ := h.class_cloud (f := f) (c := !f z) ⟨y,hy,hd,Bool.eq_not_of_ne he⟩
  have h₂ := D.bound ha
  have ht := class_total f Y (f z)
  omega

theorem concentrated_peaks (ha : Assisted f d) (hb : 1 ≤ b) (ht : t ≤ 2^b)
    (hn : 1 ≤ span b t p q) (hh : 2*(36*(span b t p q+1)^(d*2)) < 2^t)
    (hk : k < t*(4*b+9)) :
    ∃ c : Bool, (∀ y : Word, y.length = span b t p q → y ∉ sat.language → f y = c) ∧
      ∃ S : Finset (BitString t), S.card ≤ 36*(span b t p q+1)^(d*2) ∧
      ∀ u ∉ S, f (packed b p q u) = (!c) ∧ Peak f (packed b p q u) (k+1) := by
  obtain ⟨c,hc,hs⟩ := (separated_packed hb ht).concentration ha hn
    (by simpa [BitString,Fintype.card_fun] using hh)
  refine ⟨c,hc,_,hs,fun u hu => ?_⟩
  have he : f (packed b p q u) ≠ c := fun h => hu (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨F,hF⟩ := packed_isolated (p := p) (q := q) u ht hk
  refine ⟨Bool.eq_not_of_ne he,F,hF,fun v => ⟨fun hv => ?_,by rintro rfl;rw [hF.2.2.1]⟩⟩
  by_contra hv'
  exact he (hv.symm.trans (hc _ ((hF.2.1 _).trans (packed_length u ht)) (hF.2.2.2 _ hv')))


end CloudGeometry

end QGCT.Cycles
