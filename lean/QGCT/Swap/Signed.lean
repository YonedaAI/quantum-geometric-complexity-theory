module

public import QGCT.Swap.Cut

/-!
# Strict real scores and a parity prediction from the three prefixes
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

open PolynomialPanel

def Signs (x : ℝ) (b : Bool) : Prop := if b then 0 < x else x < 0

theorem gap {ι : Type} [Fintype ι] (H : ι → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, 0 < H i → δ < H i := by
  let S := univ.filter fun i => 0 < H i
  by_cases h : S.Nonempty
  · obtain ⟨i,hi,hmin⟩ := exists_min_image S H h
    have hp := (mem_filter.mp hi).2
    exact ⟨H i/2,by positivity,fun j hj => (half_lt_self hp).trans_le
      (hmin _ (mem_filter.mpr ⟨mem_univ _,hj⟩))⟩
  exact ⟨1,one_pos,fun i hi => False.elim (h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)⟩

theorem strict (h : Threshold f n k) :
    ∃ G : Word → ℝ, Low n k G ∧ ∀ x : Word, x.length = n → Signs (G x) (f x) := by
  obtain ⟨m,g,hr,hs⟩ := h
  let H (x : Word) := ∑ i, g i x
  have hl : Low n k H := ⟨m,g,hr,fun _ _ => rfl⟩
  obtain ⟨δ,hδ,hh⟩ := gap (fun i : BitString n => H (List.ofFn i))
  refine ⟨_,hl.sub (Low.constant _ _ δ),fun x hx => ?_⟩
  have ha : f x = true ↔ 0 < H x := hs x hx
  by_cases he : f x = true
  · simp only [Signs,he,↓reduceIte,sub_pos]
    subst n
    have ht := hh x.get
    rw [List.ofFn_get] at ht
    exact ht (ha.mp he)
  simpa [Signs,he] using sub_neg.mpr ((le_of_not_gt (mt ha.mpr he)).trans_lt hδ)

def product (G : Word → ℝ) (x : Word) :=
  G (branch 2 x) * (G (branch 4 x) - G (branch 1 x))

def predict (G : Word → ℝ) (x : Word) := decide (0 < product G x)

theorem low_product (hn : 24 ≤ n) {G : Word → ℝ} (h : Low n k G) :
    Low n (k+(k-1)) (product G) :=
  (restrict hn 2 h).mul (cut hn 4 1 h)

theorem prediction (hn : 24 ≤ n) {G : Word → ℝ} (h : Low n k G) :
    Threshold (predict G) n (k+(k-1)) := by
  obtain ⟨m,g,hg,hs⟩ := low_product hn h
  exact ⟨m,g,hg,fun x hx => by rw [predict,decide_eq_true_eq,hs _ hx]⟩

theorem signs {a b c : ℝ} {p q : Bool} (ha : Signs a p) (hb : Signs b (q ^^ p))
    (hc : Signs c (!p)) : decide (0 < b*(c-a)) = q := by
  cases p <;> cases q <;> simp [Signs] at * <;> nlinarith

theorem enclosing (d : ℕ) : 24 ≤ length d := by unfold length block delta; nlinarith

theorem restrict_word (v : BitString d) {i : ℕ} (hi : lane i) :
    branch i (word v 1) = word v i := by
  obtain ⟨s,h⟩ := location v
  have he : i ≤ 4 := by unfold lane at hi; omega
  simp only [branch,h 1 (by decide),h i he,List.drop_left' (Triples.Front.bits_length _)]
end QGCT.Swap
