module

public import QGCT.Swap.Conclusion
public import QGCT.Swap.Supports

/-!
# A full Hamming ball query bound after arbitrary label flips and word edits
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Swap

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
open QGCT.Consistency.Width (Regular Aligned Step Adjacent Breach Calibrated)
open QGCT.Triples (Window At)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}
local notation "liftName" => QGCT.Triples.address

open PolynomialPanel Filter
variable {g : Word → Bool} {answer : Bool → Bool} {E : Finset Word} {t M e : ℕ}

/-- If only one color contains a negative word, all the ambiguous triples
can be used in a single packing, including pairs from different swaps. -/
theorem all_pairs (hd : 0 < d) {c : Bool}
    (hc : ∀ y : Word, y.length = length d → y ∉ sat.language → f y = c) :
    Nonempty (Relay.Cloud f (length d) (collisions f d).card) := by
  let S := collisions f d
  let I := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let V (i) := (I i).val
  choose m hm using fun i => colliding (f:=f) (V i) (I i).property
  let a (i) := (m i).1
  let v : BitString d := fun _ => false
  have hx := word_length hd v (.inl rfl)
  have hl (i) := word_length hd (V i) (lanes (a i)).2
  refine ⟨word v 1,fun i => word (V i) (pos (a i)),hx,
    fun i => word_length hd _ (lanes (a i)).1,low v,fun i => (hm i).1,
    fun i => ?_,fun i j w h h' => ?_⟩
  · have h := hm i
    exact (h.2.2.1.trans h.2.2.2.symm).trans
      ((hc _ (hl i) h.2.1).trans (hc _ hx (low _)).symm)
  exact I.injective (Subtype.ext (across (lanes (a i)).1 (lanes (a j)).1 h h'))

theorem intact (hd : 0 < d) (hg : ∀ x, x.length = length d → x ∉ E → g x = answer (f x)) :
    (collisions f d).card ≤ (collisions g d).card + E.card := by
  refine (spared (collisions f d) E).trans (Nat.add_le_add_right (card_le_card ?_) _)
  intro v hv
  obtain ⟨hv,hh⟩ := mem_filter.mp hv
  obtain ⟨a,b,h⟩ := (mem_filter.mp hv).2
  have hu (i) (hi : lane i) := hg (word v i) (word_length hd v hi)
    (fun hx => hh _ hx (in_region v i))
  exact mem_filter.mpr ⟨mem_univ _,a,answer b,h.1,h.2.1,
    (hu _ (lanes a).1).trans (congrArg answer h.2.2.1),
    (hu _ (lanes a).2).trans (congrArg answer h.2.2.2)⟩

theorem robust_cloud (hd : 0 < d) (hm : M + E.card ≤ (collisions f d).card) (ht : 2*M ≤ 2^d)
    (hg : ∀ x, x.length = length d → x ∉ E → g x = answer (f x)) :
    ∃ z ≥ M, Nonempty (Relay.Cloud g (length d) z) := by
  rcases dichotomy hd g with ⟨_,hc,_⟩|⟨z,hz,h⟩
  · exact ⟨_,Nat.le_of_add_le_add_right (hm.trans (intact hd hg)),all_pairs hd hc⟩
  exact ⟨z,by omega,h⟩

theorem necessary_queries (hk : Cost f d k) (hd : k+(k-1)+2*r < d)
    (hg : ∀ x, x.length = length d → x ∉ E → g x = answer (f x))
    (h : resources g (length d) t) : (ball d r).card ≤ E.card + 36*t^2 := by
  by_contra! hb
  have hu : 2*(ball d r).card ≤ 2^d := half (by omega)
  have hm := many hk hd
  obtain ⟨z,hz,⟨C⟩⟩ := robust_cloud (M:=36*t^2+1) (by omega) (by omega) (by omega) hg
  obtain ⟨Z,inst,D,ht,hs⟩ := h (g C.base)
  have := (C.energy D hs).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))
  omega

theorem assisted_cost (ha : Relay.Assisted f e) :
    ∀ᶠ d : ℕ in atTop, ∀ k, Cost f d k → d ≤ k+(k-1)+4*e+2 := by
  filter_upwards [plenty 36 (e*2)] with d hh
  intro k hk
  by_contra! hn
  rw [pow_mul] at hh
  have hb := necessary_queries (r:=e*2+1) (E:=∅) (answer:=id) hk (by omega)
    (fun _ _ _ => rfl) (ha _)
  exact hh.not_ge (by simpa using hb)
end QGCT.Swap
