module

public import QGCT.Masking.NoiseMachine

/-!
# Averaging coordinate paths over all starting points

For fixed displacement each intermediate vertex is a permutation of
the starting point. Consequently each bad transition costs at most
its number of exceptions. One starting point realizes the average
bound simultaneously for the complete truth table.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.Moments
open Cslib.Circuits.Boolean (interpretation)

namespace Noise.Machine

variable {n s B : ℕ} (C : Machine n s) (f : BooleanFunction n)

def misses (S : Finset (Fin n)) (z : BitString n → BitString n → BitString s)
    (x : BitString n) : Finset (BitString n) :=
  univ.filter fun a => z a x ≠ C.state f (shift a (clip S x))

theorem misses_insert (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    (z : BitString n → BitString n → BitString s) (x : BitString n) :
    #(C.misses f (insert i S) (fun a => C.advance i (z a)) x) ≤
      #(C.errorSet f i) + #(C.misses f S z x) := by
  let D := (C.errorSet f i).image (shift (clip S x))
  apply le_trans _ ((card_union_le D (C.misses f S z x)).trans
    (Nat.add_le_add_right card_image_le _))
  apply card_le_card
  intro a ha
  by_contra h
  have hm := (not_or.mp (mt mem_union.mpr h))
  have he : z a x = C.state f (shift a (clip S x)) :=
    by_contra fun hn => hm.2 (mem_filter.mpr ⟨mem_univ _,hn⟩)
  have hu : C.state f (shift (oneBit i) (shift a (clip S x))) =
      C.step i (C.state f (shift a (clip S x))) := by
    by_contra hn
    exact hm.1 (mem_image.mpr ⟨shift a (clip S x),mem_filter.mpr ⟨mem_univ _,hn⟩,
      by rw [shift_comm a,shift_twice]⟩)
  apply (mem_filter.mp ha).2
  cases hx : x i
  · have hh : clip (insert i S) x = clip S x := by
      funext j
      by_cases hj : j = i <;> simp [clip,hj,hx,hi]
    simp [advance,hx,he,hh]
  have hh : clip (insert i S) x = shift (oneBit i) (clip S x) := by
    funext j
    by_cases hj : j = i <;> simp [clip,hj,hx,hi,shift,oneBit]
  change C.advance i (z a) x = C.state f (shift a (clip (insert i S) x))
  rw [advance,ite_eq_left hx,he,← hu,hh,shift_assoc,shift_assoc,shift_comm a]

theorem run (h : C.Cheap B) (S : Finset (Fin n)) :
    ∃ z : BitString n → BitString n → BitString s,
      (∀ a, Synthesis interpretation (inputs n) (wires (z a)) (s + #S * (s * (B+4)))) ∧
      ∀ x, #(C.misses f S z x) ≤ C.mistakes f S := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun a _ => C.state f a,fun a => ?_,fun x => ?_⟩
    · simpa [wires] using (Synthesis.family (fun j _ => C.state f a j) (fun _ => 1)
        (fun j => Synthesis.const (s := inputs n) _))
    have he : clip ∅ x = origin n := by funext i; simp [clip,origin]
    simp [misses,he]
  | @insert i S hi ih =>
    obtain ⟨z,hz,he⟩ := ih
    refine ⟨fun a => C.advance i (z a),fun a => ?_,fun x => ?_⟩
    · have hh := (hz a).trans (C.synthesize_step h i (z a))
      exact hh.mono .rfl .rfl (by simp [card_insert_of_notMem hi]; exact le_of_eq (by ring))
    rw [mistakes,sum_insert hi]
    exact (C.misses_insert f S i hi z x).trans (Nat.add_le_add_left (he x) _)

theorem run_output (h : C.Cheap B) :
    ∃ a : BitString n, ∃ v : BooleanFunction n, size v ≤ s + n * (s * (B+4)) ∧
      edits (translates f a) v ≤ C.mistakes f univ := by
  obtain ⟨z,hz,he⟩ := C.run f h univ
  let u := fun a x => z a x C.out
  have hh (x) : #{a | translates f a x ≠ u a x} ≤ C.mistakes f univ := by
    apply le_trans _ (he x)
    apply card_le_card
    intro a ha
    have hx : clip univ x = x := by funext; simp
    refine mem_filter.mpr ⟨mem_univ _,fun he => (mem_filter.mp ha).2 ?_⟩
    simp only [u,he,hx,output,translates]
  have ht : ∃ a, edits (translates f a) (u a) ≤ C.mistakes f univ := by
    by_contra! hn
    have hs := sum_lt_sum_of_nonempty univ_nonempty fun a _ => hn a
    have hc (p : BitString n → Prop) [DecidablePred p] : #{x | p x} =
        ∑ x, if p x then 1 else 0 := by rw [sum_boole,Nat.cast_id]
    simp only [edits,hc] at hs
    rw [sum_comm] at hs
    apply hs.not_ge
    exact sum_le_sum fun x _ => by simpa only [hc] using hh x
  obtain ⟨a,ha⟩ := ht
  refine ⟨a,u a,?_,ha⟩
  have hu : {u a} ⊆ wires (z a) := Set.singleton_subset_iff.mpr ⟨C.out,rfl⟩
  simpa [size] using ((hz a).mono .rfl hu le_rfl).complexity_le

theorem cost (h : C.Cheap B) :
    size f ≤ n + (s + n * (s * (B+4)) + C.mistakes f univ * (2*n+2) + 5) := by
  obtain ⟨a,v,hv,he⟩ := C.run_output f h
  have hc : size (translates f a ∘ shift a) ≤ n + size (translates f a) :=
    (complexity_comp_le (I := interpretation) (shift a) (single (translates f a))).trans
      (Nat.add_le_add_right (shift_size a) _)
  have hh : translates f a ∘ shift a = f := by funext; simp [translates,shift_twice]
  rw [hh] at hc
  apply hc.trans
  apply Nat.add_le_add_left
  exact (edits_cost _ v).trans (by gcongr)

end Noise.Machine

end QGCT.Masking
