module

public import QGCT.Uniform.Selector
public import Mathlib.Data.Set.Card

/-!
# Exact capacity of the stationary sector

For a set B in EXP the detector moves only finitely many words of
B iff a finite family of polynomial-time languages isolates each
word of B in its length sector. Equivalently *every* subset of B,
with no effectiveness restriction, has constant advice. The bound
on the number of such words at a single length is uniform in length.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open scoped Classical

namespace QGCT.Uniform.Level

variable {B A : Set Word}

theorem finite_join {S : Set (Set Word)} (hs : S.Finite) (hp : S ⊆ P encBits) :
    ⋃₀ S ∈ P encBits := by
  induction S,hs using Set.Finite.induction_on with
  | empty => rw [Set.sUnion_empty]; exact Set.finite_empty.mem_P
  | @insert L S _ _ ih =>
    rw [Set.sUnion_insert]
    exact union_mem_P (hp (Set.mem_insert _ _)) (ih ((Set.subset_insert _ _).trans hp))

theorem Covered.every (h : Covered B) (hA : A ⊆ B) : Advice A := by
  obtain ⟨k,hk⟩ := h
  let S := Set.range (fun i : Fin k => requirement i)
  have hs : S.Finite := Set.finite_range _
  have hp : S ⊆ P encBits := by
    rintro _ ⟨i,rfl⟩
    exact requirement_mem_P _
  refine ⟨Set.sUnion '' {T | T ⊆ S},hs.finite_subsets.image _,?_,fun n => ?_⟩
  · rintro _ ⟨T,hT,rfl⟩
    exact finite_join (hs.subset hT) (Set.Subset.trans hT hp)
  let T := {L ∈ S | ∃ x ∈ A, x.length = n ∧ Isolates L x}
  refine ⟨⋃₀ T,⟨T,fun _ hx => hx.1,rfl⟩,fun x hx => ?_⟩
  rw [Set.mem_sUnion]
  constructor
  · intro ha
    obtain ⟨i,hi,hh⟩ := hk _ (hA ha)
    exact ⟨requirement i,⟨⟨⟨i,hi⟩,rfl⟩,x,ha,hx,hh⟩,hh.1⟩
  rintro ⟨L,⟨_,y,hy,hy',hi⟩,hL⟩
  rwa [← hi.2 x hL (hx.trans hy'.symm)]

def Width (B : Set Word) (k : ℕ) := ∀ n, {x ∈ B | x.length = n}.ncard ≤ k

theorem Covered.width (h : Covered B) : ∃ k, Width B k := by
  obtain ⟨k,hk⟩ := h
  let f (x : Word) := if h : x ∈ B then (hk x h).choose else 0
  have hf (x) (hx : x ∈ B) : f x < k ∧ Isolates (requirement (f x)) x := by
    simpa only [f,dite_eq_left hx] using (hk x hx).choose_spec
  refine ⟨k,fun n => ?_⟩
  have hi : Set.InjOn f {x ∈ B | x.length = n} := by
    rintro x ⟨hx,hn⟩ y ⟨hy,hm⟩ he
    exact (hf x hx).2.2 y (by rw [he]; exact (hf y hy).2.1) (hm.trans hn.symm)
  have ht := Set.ncard_le_ncard_of_injOn (s := {x ∈ B | x.length = n})
    (t := ↑(Finset.range k)) f
    (fun x hx => Finset.mem_range.mpr (hf x hx.1).1) hi
  simpa only [Set.ncard_coe_finset,Finset.card_range] using ht

theorem Covered.fixed (h : Covered B) {S : Quiet} (he : Preserves S.pair) :
    ∀ᶠ x in cofinite, x ∈ B → swap S.pair x = x := by
  obtain ⟨k,hk⟩ := h
  have ht (i) (_ : i ∈ Set.Iio k) :
      ∀ᶠ x in cofinite, swap S.pair x ∈ requirement i ↔ x ∈ requirement i :=
    (swap_cofinite_iff S.pair (P := (· ∈ requirement i))).mpr
      (S.quiet _ (requirement_mem_P i))
  filter_upwards [(eventually_all_finite (Set.finite_Iio k)).mpr ht] with x hx
  intro hb
  obtain ⟨i,hi,hs⟩ := hk x hb
  exact (hs.2 _ ((hx i hi).mpr hs.1) (he.invariant _)).symm

namespace Detector

variable (U : Detector)

theorem hit (hb : B ∈ EXP encBits) (hn : ¬Covered B) :
    ∃ᶠ n in atTop, U.pair (n,false) ∈ B :=
  (U.oriented_often (Isolation.preserves_exp hb) (mt Isolation.covered hn)).mono
    fun _ hx => Isolation.subset _ hx.1

theorem capacity (hb : B ∈ EXP encBits) :
    (∀ᶠ x in cofinite, x ∈ B → swap U.pair x = x) ↔ Covered B := by
  refine ⟨fun h => ?_,fun h => h.fixed U.preserves⟩
  by_contra hn
  obtain ⟨n,hx,hh⟩ := ((U.hit hb hn).and_eventually
    ((port_infinity U.pair false).eventually h)).exists
  have he : swap U.pair (U.pair (n,false)) = U.pair (n,false) := hh hx
  rw [swap_apply] at he
  exact (by decide : true ≠ false) (Prod.mk.inj (U.pair.injective he)).2

theorem all_subsets (hb : B ∈ EXP encBits) :
    (∀ᶠ x in cofinite, x ∈ B → swap U.pair x = x) ↔ ∀ A ⊆ B, Advice A := by
  rw [U.capacity hb]
  exact ⟨fun h _ ha => h.every ha,fun h => Isolation.covered (h _ (Isolation.subset B))⟩

theorem exp_subsets (hb : B ∈ EXP encBits) :
    (∀ᶠ x in cofinite, x ∈ B → swap U.pair x = x) ↔
      ∀ A ⊆ B, A ∈ EXP encBits → Advice A := by
  rw [U.capacity hb]
  exact ⟨fun h _ ha _ => h.every ha,fun h =>
    Isolation.covered (h _ (Isolation.subset B) (Isolation.preserves_exp hb))⟩

theorem bounded (hb : B ∈ EXP encBits) (hf : ∀ x ∈ B, swap U.pair x = x) :
    ∃ k, Width B k :=
  ((U.capacity hb).mp (Eventually.of_forall hf)).width

end Detector
end QGCT.Uniform.Level
