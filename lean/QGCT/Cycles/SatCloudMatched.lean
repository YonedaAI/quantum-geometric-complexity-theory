module

public import QGCT.Cycles.SatCloudEdge

/-!
# Exponentially many disjoint monochromatic edges on canonical SAT words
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

def Canonical (x : Word) := ∃ φ : CNF ℕ, x = encCNF φ

theorem canonical_panel (x y : BitString d) : Canonical (panel p q x y) := by
  refine ⟨chain x ++ filler p q ++ entries y,?_⟩
  rw [concat,concat]
  rfl

structure Matched (f : Word → Bool) (n r : ℕ) where
  color : Bool
  yes : Fin r → Word
  no : Fin r → Word
  yes_inj : Function.Injective yes
  no_inj : Function.Injective no
  yes_length : ∀ i, (yes i).length = n
  no_length : ∀ i, (no i).length = n
  formulas : ∀ i, Canonical (yes i) ∧ Canonical (no i)
  positive : ∀ i, yes i ∈ sat.language
  negative : ∀ i, no i ∉ sat.language
  common : ∀ i, f (yes i) = color ∧ f (no i) = color
  edge : ∀ i, Edge (yes i) (no i)
  disjoint : ∀ i j w, row n (yes i) w = true → row n (yes j) w = true → i = j

def Matched.cloud (D : Matched f n r) (hr : 0 < r) : Cloud f n r where
  base := D.no ⟨0,hr⟩
  sample := D.yes
  base_length := D.no_length _
  sample_length := D.yes_length
  dark := D.negative _
  light := D.positive
  same i := (D.common i).1.trans (D.common _).2.symm
  orthogonal := D.disjoint

theorem monochromatic (f : BitString (r+1) → Bool) :
    ∃ b : Bool, ∃ a : Fin (2^r) ↪ BitString (r+1), ∀ i, f (a i) = b := by
  let S (b) := univ.filter fun u => f u = b
  have hh : (S true).card + (S false).card = 2^r * 2 := by
    simpa only [S,Bool.not_eq_true,card_univ,BitString,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin,pow_succ] using
      card_filter_add_card_filter_not (s := univ) (fun u => f u = true)
  have hh' : ∃ b, 2^r ≤ (S b).card := by
    by_contra! h
    have := h true
    have := h false
    omega
  obtain ⟨b,hb⟩ := hh'
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2^r)) ≤ Fintype.card (S b) by simpa using hb)
  refine ⟨b,⟨fun i => (e i).val,fun _ _ he => e.injective (Subtype.ext he)⟩,fun i => ?_⟩
  exact (mem_filter.mp (e i).property).2

theorem Threshold.matched (h : Threshold f (length (k+1+(r+1)) p q) k) :
    Nonempty (Matched f (length (k+1+(r+1)) p q) (2^r)) := by
  choose u j hp using h.pair
  let z (v : BitString (r+1)) := flip (j v) (u v)
  let Y (v) := varying k p q v (u v)
  let N (v) := varying k p q v (z v)
  obtain ⟨b,a,ha⟩ := monochromatic (fun v => f (Y v))
  have hy : Function.Injective (Y ∘ a) := (varying_injective p q u).comp a.injective
  have hn : Function.Injective (N ∘ a) := (varying_injective p q z).comp a.injective
  refine ⟨⟨b,Y ∘ a,N ∘ a,hy,hn,fun _ => varying_length ..,fun _ => varying_length ..,
    fun i => ⟨canonical_panel ..,canonical_panel ..⟩,fun i => (hp (a i)).1,
    fun i => (hp (a i)).2.1,fun i => ⟨ha i,(hp (a i)).2.2.trans (ha i)⟩,
    fun _ => varying_edge ..,?_⟩⟩
  intro i l w hi hl
  exact hy (congrArg (panel p q (fun _ => true)) (panel_disjoint hi hl))

theorem Threshold.cloud (h : Threshold f (length (k+1+(r+1)) p q) k) :
    Nonempty (Cloud f (length (k+1+(r+1)) p q) (2^r)) := by
  obtain ⟨D⟩ := h.matched
  exact ⟨D.cloud (by positivity)⟩

theorem Threshold.at_size (h : Threshold f n k) (hn : 8*factor n ≤ n)
    (hk : k+2 ≤ 2*size n) : Nonempty (Matched f n (2^(2*size n-k-2))) := by
  obtain ⟨p,q,he,_⟩ := every_length hn
  let r := 2*size n-k-2
  have hh : length (k+1+(r+1)) p q = n := by
    rw [show k+1+(r+1) = 2*size n by unfold r;omega,he]
  have ht : Threshold f (length (k+1+(r+1)) p q) k := hh.symm ▸ h
  have hm := ht.matched
  rw [hh] at hm
  exact hm

end CloudGeometry

end QGCT.Cycles
