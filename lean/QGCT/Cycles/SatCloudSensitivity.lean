module

public import QGCT.Cycles.SatCloudBoundaryBits

/-!
# Mixed one-bit pairs under a sensitivity bound

Only the label sensitivity on the exhibited satisfiable rows matters.
The negative partners preserve the entire independent header and are
themselves pairwise distinct.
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


variable {b t : ℕ}

def sensitive (f : Word → Bool) (x : Word) :=
  (range x.length).filter fun j => f (toggle x j) ≠ f x

def Bounded (n k : ℕ) (f : Word → Bool) :=
  ∀ x : Word, x.length = n → x ∈ sat.language → (sensitive f x).card ≤ k

theorem Certificate.sensitivity {x : Word} (h : Certificate k f x) :
    (sensitive f x).card ≤ k := by
  obtain ⟨S,hs,he⟩ := h
  refine (card_le_card (t := S.image Fin.val) ?_).trans (card_image_le.trans hs)
  intro j hj
  by_contra hn
  apply (mem_filter.mp hj).2
  symm
  apply he _ (toggle_length ..)
  intro i hi
  have hh : j ≠ i.val := fun h => hn (mem_image.mpr ⟨i,hi,h.symm⟩)
  rw [toggle,List.getElem?_modify]
  simp [hh]

theorem candidate_sensitive (b p q t : ℕ) (u : BitString r)
    (h : ∀ j, j+1 < 9*t →
      f (toggle (needle b p q t u) ((header b p q u).length+j)) ≠ f (needle b p q t u)) :
    9*t-1 ≤ (sensitive f (needle b p q t u)).card := by
  let shift := fun j => (header b p q u).length+j
  have hi : Function.Injective shift := fun _ _ he => Nat.add_left_cancel he
  have hs : (range (9*t-1)).image shift ⊆ sensitive f (needle b p q t u) := by
    intro i he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    have hl := mem_range.mp hj
    refine mem_filter.mpr ⟨mem_range.mpr ?_,h j (by omega)⟩
    rw [needle,List.length_append,tiles_length]
    exact Nat.add_lt_add_left (by omega) _
  simpa only [card_image_of_injective _ hi,card_range] using card_le_card hs

theorem needle_pair (b p q t : ℕ) (u : BitString r)
    (h : (sensitive f (needle b p q t u)).card < 9*t-1) :
    ∃ x, x ∉ sat.language ∧ x.length = (needle b p q t u).length ∧
      Edge (needle b p q t u) x ∧ f x = f (needle b p q t u) ∧
      x.take (header b p q u).length = header b p q u := by
  have hh := mt (candidate_sensitive (f := f) b p q t u) h.not_ge
  push Not at hh
  obtain ⟨j,hj,he⟩ := hh
  refine ⟨_,needle_toggle b p q t u j hj,toggle_length ..,toggle_edge ?_,he,?_⟩
  · rw [needle,List.length_append,tiles_length];omega
  rw [needle,toggle_append,List.take_left]

structure Neighbors (f : Word → Bool) (n r : ℕ) where
  yes : Fin r → Word
  no : Fin r → Word
  separated : Separated yes n
  injective : Function.Injective no
  lengths : ∀ i, (no i).length = n
  dark : ∀ i, no i ∉ sat.language
  pairs : ∀ i, Edge (yes i) (no i)
  color : Bool
  common : ∀ i, f (yes i) = color ∧ f (no i) = color

def Neighbors.cloud (N : Neighbors f n r) (hr : 0 < r) : Cloud f n r where
  base := N.no ⟨0,hr⟩
  sample := N.yes
  base_length := N.lengths _
  sample_length := N.separated.lengths
  dark := N.dark _
  light := N.separated.positive
  same i := (N.common i).1.trans (N.common _).2.symm
  orthogonal := N.separated.disjoint

theorem Bounded.pairs (h : Bounded (extent b (r+1) p q t) k f)
    (hb : 1 ≤ b) (hr : r+1 ≤ 2^b) (hk : k < 9*t-1) :
    Nonempty (Neighbors f (extent b (r+1) p q t) (2^r)) := by
  let Y := fun u : BitString (r+1) => needle b p q t u
  have hs : Separated Y (extent b (r+1) p q t) := needle_separated hb hr
  choose Z hZ using fun u => needle_pair b p q t u
    ((h _ (hs.lengths u) (hs.positive u)).trans_lt hk)
  obtain ⟨c,e,hc⟩ := monochromatic (f ∘ Y)
  have he : Separated (Y ∘ e) (extent b (r+1) p q t) :=
    ⟨fun _ => hs.lengths _,fun _ => hs.positive _,
      fun _ _ _ h₁ h₂ => e.injective (hs.disjoint _ _ _ h₁ h₂)⟩
  refine ⟨⟨Y ∘ e,Z ∘ e,he,?_,fun i => (hZ _).2.1.trans (he.lengths i),
    fun _ => (hZ _).1,fun _ => (hZ _).2.2.1,c,fun i =>
      ⟨hc i,(hZ _).2.2.2.1.trans (hc i)⟩⟩⟩
  intro i j hi
  have hh (u : BitString (r+1)) : (Z u).take (span b (r+1) (p+1) (q+1)) =
      header b p q u := by
    have hu := (hZ u).2.2.2.2
    unfold header at hu ⊢
    rwa [packed_length _ hr] at hu
  apply e.injective
  apply header_injective b p q
  dsimp only
  rw [← hh,← hh,show Z (e i) = Z (e j) from hi]


theorem Bounded.neighbors (h : Bounded n k f) (hr : 1 ≤ r)
    (hk : k + pinCost r + 229 < n) :
    Nonempty (Neighbors f n (2^(r-1))) := by
  cases r with
  | zero => omega
  | succ r =>
    obtain ⟨p,q,he⟩ := fill_tiles (r := r+1) (n := n) (by omega)
    have hf : Bounded (extent (r+1).size (r+1) p q (tileCount n (r+1))) k f := he.symm ▸ h
    have hb : 1 ≤ (r+1).size := Nat.lt_size.mpr (by simp)
    have hd : k < 9*tileCount n (r+1)-1 := by unfold tileCount;omega
    have hc := hf.pairs hb (Nat.size_le.mp le_rfl).le hd
    rwa [he] at hc

theorem assisted_sensitivity (ha : Assisted f d) (h : Bounded n k f) :
    n ≤ k + pinCost (sufficientPins n d) + 229 := by
  by_contra! he
  obtain ⟨D⟩ := h.neighbors (r := sufficientPins n d) (by unfold sufficientPins;omega) he
  exact (exceeds n d).not_ge ((D.cloud (by positivity)).bound ha)

theorem assisted_certificates (ha : Assisted f d)
    (h : ∀ x : Word, x.length = n → x ∈ sat.language → Certificate k f x) :
    n ≤ k + pinCost (sufficientPins n d) + 229 :=
  assisted_sensitivity ha (fun x hx hp => (h x hx hp).sensitivity)

end CloudGeometry

end QGCT.Cycles
