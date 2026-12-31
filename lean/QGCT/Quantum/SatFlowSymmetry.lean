module

public import QGCT.Quantum.SatFlowColumns

/-!
# Hamming layers inside single row-permutation orbits
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open QGCT.Quantum.Unbranched

variable {R P : Finset (Pins C)} {v w : Pins C}

variable {d : BitString (Span b) → BitString L} {f : Dictionary b}
    {u v' : BitString (Count b)}

lemma bool_perm (h : (ones x).card = (ones y).card) :
    (List.ofFn x).Perm (List.ofFn y) := by
  have hf (z : BitString n) :
      (ones z).card + (univ.filter fun i => z i = false).card = n := by
    simpa [ones] using card_filter_add_card_filter_not (s:=univ) (fun i => z i = true)
  rw [List.perm_iff_count]
  intro c
  rw [List.count_ofFn,List.count_ofFn]
  cases c
  · have := hf x
    have := hf y
    omega
  exact h

def strip (j : Fin b) (x : BitString (Rows b)) :=
  restrictTo (column j) (fun _ => false) x

lemma strip_row (j : Fin b) (x : BitString (Rows b)) (i : Fin (Rows b)) :
    row (strip j x) i = fun v => if v = j then x i else false := by
  funext v
  by_cases he : v = j
  · subst v
    rw [ite_eq_left rfl]
    exact restrict_in (column j) (fun _ => false) x i
  rw [ite_eq_right he]
  refine restrict_out (π:=column j) (j:=finProdFinEquiv (i,v)) ?_ (fun _ => false) x
  rintro ⟨w,hw⟩
  exact he (congrArg Prod.snd (finProdFinEquiv.injective hw)).symm

lemma strip_orbit (j : Fin b) {x y : BitString (Rows b)} (h : (ones x).card = (ones y).card) :
    inventory (strip j x) = inventory (strip j y) := by
  have hv := (bool_perm h).map (fun t (v : Fin b) => if v = j then t else false)
  rw [List.map_ofFn,List.map_ofFn] at hv
  rw [inventory_eq]
  simp only [strip_row]
  exact hv

def layer (n r : ℕ) := univ.filter fun x : BitString n => (ones x).card = r

lemma shell_union (n : ℕ) : shell n = layer n (n/2) ∪ layer n (n/2+1) := by
  ext x
  simp [layer]

variable {K : Type} [DecidableEq K] {θ : BitString n → K}

lemma shell_pair (h₀ : ((layer n (n/2)).image θ).card ≤ 2^k)
    (h₁ : ((layer n (n/2+1)).image θ).card ≤ 2^k) :
    shellEntropy θ ≤ ((k+1:ℕ):ℝ) := by
  apply shell_support
  rw [shell_union,image_union,pow_succ,mul_two]
  exact (card_union_le _ _).trans (Nat.add_le_add h₀ h₁)

lemma strip_layer (j : Fin b) (r : ℕ) (h : ∀ z,
    ((block inventory z).image (sharedRecord C d f)).card ≤ 2^k) :
    ((layer (Rows b) r).image (sharedRecord C d f ∘ strip j)).card ≤ 2^k := by
  rcases (layer (Rows b) r).eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  refine (card_le_card ?_).trans (h (inventory (strip j x)))
  intro v hv
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨strip j y,mem_block.mpr
    (strip_orbit j ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm)),rfl⟩

lemma strip_bound (j : Fin b) (h : ∀ z,
    ((block inventory z).image (sharedRecord C d f)).card ≤ 2^k) :
    localEntropy C (bind d f) (column j) (fun _ => false) ≤ ((k+1:ℕ):ℝ) :=
  shell_pair (strip_layer j _ h) (strip_layer j _ h)

end QGCT.Quantum.SatFlow
