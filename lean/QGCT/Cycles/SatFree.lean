module

public import QGCT.Cycles.SatAdvice

/-!
# The exact freely varying coordinates of the binary SAT face

At every length n ≥ 5 the face contains 2^(floor(n/2)−1) inputs. The
comparison verifier deletes exactly half of their yes answers.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

def exposed (n : ℕ) := univ.image (freeCoord (n := n))

theorem exposed_size (n : ℕ) : (exposed n).card = n/2-1 := by
  rw [exposed, card_image_of_injective _ (freeCoord_injective n),card_univ,Fintype.card_fin]

theorem exposed_iff (hn : 5 ≤ n) (j : Fin n) : j ∈ exposed n ↔ freePosition j := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact freeCoord_free _
  intro h
  rcases h with h|⟨hj,hj'⟩
  · refine mem_image.mpr ⟨⟨0,by omega⟩,mem_univ _,?_⟩
    exact Fin.ext h.symm
  have hi : (j.val-3)/2 < n/2-1 := by omega
  refine mem_image.mpr ⟨⟨(j.val-3)/2,hi⟩, mem_univ _, ?_⟩
  apply Fin.ext
  simp only [freeCoord]
  rcases hj' with ⟨k,hk⟩|he <;> split <;> omega

theorem required_marker (v : List Bool) (hv : dropDelimited v = []) (i : ℕ)
    (hi : Even i) (hl : i+1 < v.length) : v[i] = true := by
  match v with
  | [] => simp at hl
  | [_] => simp at hl
  | false :: _ :: _ => simp at hv
  | true :: u :: w =>
    cases i with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => simp at hi
      | succ k =>
        obtain ⟨a,ha⟩ := hi
        exact required_marker w hv k ⟨a-1,by omega⟩ (by simp only [List.length_cons] at hl; omega)

theorem fixed_coordinate (hn : 5 ≤ n) (x : BitString n) (hx : inside x)
    (j : Fin n) (hj : j ∉ exposed n) : x j = decide (j.val ≠ 2 ∧ j.val ≠ 4) := by
  obtain ⟨t,v,he,hv⟩ := (face_iff _).mp hx
  rw [exposed_iff hn] at hj
  unfold freePosition at hj
  have hl : n = 5 + v.length := by
    have := congrArg List.length he
    rw [List.length_ofFn,List.length_append] at this
    exact this
  have hu : x j = (header t ++ v)[j.val]'(by rw [← he, List.length_ofFn]; exact j.isLt) := by
    simp [← he]
  rw [hu]
  by_cases hi : j.val < 5
  · rw [List.getElem_append_left (show j.val < (header t).length from hi)]
    have hcases : j.val = 0 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
    rcases hcases with h|h|h|h <;> simp [h,header]
  have hp : Even (j.val-5) := by
    have hodd : ¬Even j.val := fun h => hj (.inr ⟨by omega,.inl h⟩)
    obtain ⟨a,ha⟩ := Nat.not_even_iff_odd.mp hodd
    exact ⟨a-2,by omega⟩
  have hlast : j.val+1 ≠ n := fun h => hj (.inr ⟨by omega,.inr h⟩)
  rw [List.getElem_append_right (show (header t).length ≤ j.val by exact le_of_not_gt hi)]
  have h2 : j.val ≠ 2 := by omega
  have h4 : j.val ≠ 4 := by omega
  rw [decide_eq_true (And.intro h2 h4)]
  exact required_marker v hv _ hp (by omega)

theorem inside_eq (hn : 5 ≤ n) {x y : BitString n} (hx : inside x) (hy : inside y)
    (h : ∀ j ∈ exposed n, x j = y j) : x = y := by
  funext j
  by_cases hj : j ∈ exposed n
  · exact h j hj
  exact (fixed_coordinate hn x hx _ hj).trans (fixed_coordinate hn y hy _ hj).symm

theorem face_count (hn : 5 ≤ n) :
    (univ.filter fun x : BitString n => inside x).card = 2^(n/2-1) := by
  apply le_antisymm _ (card_inside hn)
  let f : {x : BitString n // inside x} → BitString (n/2-1) := fun x i => x.val (freeCoord i)
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply inside_eq hn x.property y.property
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact congrFun h i
  have h := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_subtype] at h
  simpa [BitString] using h

theorem altered_count (hn : 5 ≤ n) :
    (univ.filter (fun x : BitString n => altered x)).card = 2^(n/2-2) := by
  have h := card_altered hn
  rw [face_count hn, show n/2-1 = n/2-2+1 by omega,pow_succ] at h
  omega

end PrefixGeometry

end QGCT.Cycles
