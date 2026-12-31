module

public import QGCT.Gap.BackgroundPrice

/-!
# Conditional production costs with reusable auxiliary pools

Require the computation to start with a supplied pool instead of
the empty pool. Input transformations in both directions identify
the resulting relative cost with the ordinary cost of a larger
task, up to a fixed term per copy.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Background

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {H : Pool n} {W : Pool m} {φ : BitString m → BitString n}
  {A B : Multiset (Pool n)}

open Tournament Voting

open Slices.Cut (reserveCost reserve_spec reserve_le reserve_zero)

variable {R : ℕ} {Y : Multiset (Pool m)} {U : Pool m} {X : Pool n}
  {ψ : BitString n → BitString m}

def relative (W U : Pool m) (R N : ℕ) :=
  sInf {c | ∃ Z : Multiset (Pool m), Z.card = R ∧ Run (rules m) (Z+N • {W}) (Z+N • {U}) c}

theorem relative_le (hy : Y.card = R)
    (hr : Run (rules m) (Y+N • {W}) (Y+N • {U}) c) : relative W U R N ≤ c :=
  Nat.sInf_le (s:={d | ∃ Z : Multiset (Pool m), Z.card = R ∧
    Run (rules m) (Z+N • {W}) (Z+N • {U}) d}) ⟨Y,hy,hr⟩

theorem relative_spec (W U : Pool m) (R N : ℕ) :
    ∃ Y : Multiset (Pool m), Y.card = R ∧ Run (rules m) (Y+N • {W}) (Y+N • {U})
      (relative W U R N) := by
  obtain ⟨Y,hY,hr⟩ := reserve_spec U R N
  have hu := (((discard_run (Set.empty_subset W)).smul N).left Y).trans hr
  exact Nat.sInf_mem (s:={d | ∃ Z : Multiset (Pool m), Z.card = R ∧
    Run (rules m) (Z+N • {W}) (Z+N • {U}) d}) ⟨_,Y,hY,hu⟩

theorem relative_lower (h : Release φ H W) (hh : H ⊆ S) (hu : U ⊆ transport φ W S)
    (R N : ℕ) : relative W U R N + N*Nat.card H ≤ reserveCost S R N := by
  obtain ⟨Z,hZ,hr⟩ := reserve_spec S R N
  obtain ⟨Y,d,hY,hd,he⟩ := h.reserve hh hr
  have hv := relative_le (hY.trans hZ) (hd.trans (((discard_run hu).smul N).left _))
  rw [Nat.mul_zero,add_zero] at hv
  exact (Nat.add_le_add_right hv _).trans he

structure Supply (ψ : BitString n → BitString m) (W : Pool m) (X : Pool n) : Prop where
  start : coordinates ψ ⊆ X
  initial : ∀ f ∈ W, f ∘ ψ ∈ X

theorem relative_upper (h : Supply ψ W X) (hs : S ⊆ transport ψ X U) (R N : ℕ) :
    reserveCost S R N ≤ relative W U R N + N*poolCost X := by
  obtain ⟨Y,hY,hr⟩ := relative_spec W U R N
  have he : transport ψ X W = X := by
    apply Set.union_eq_self_of_subset_right
    rintro _ ⟨f,hf,rfl⟩
    exact h.initial _ hf
  have hu := transport_run h.start hr
  simp only [Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,he] at hu
  have hh := reserve_le (Z:=Y.map (transport ψ X)) (by rw [Multiset.card_map,hY] : _ = R)
    ((((pool_run X).smul N).left _).trans (hu.trans (((discard_run hs).smul N).left _)))
  simpa only [Nat.mul_zero,add_zero,Nat.add_comm] using hh

theorem Supply.release (h : Supply ψ W X) : Release ψ ∅ X :=
  ⟨h.start,by simp,by simp⟩

theorem Supply.price (h : Supply ψ W X) (hs : S ⊆ transport ψ X U) (p : SubmodPrice n b) :
    ∃ q : SubmodPrice m b, q.value W = 0 ∧ p.value S ≤ q.value U + poolCost X*b := by
  let q := h.release.restore p
  refine ⟨q,h.release.zero p h.initial (by simp),?_⟩
  have ht : p.value S - p.value X + Nat.card (∅ : Pool m)*b ≤ q.value U :=
    h.release.lower p (Set.empty_subset _) hs
  have : p.value X ≤ poolCost X*b := p.value_le X
  omega

structure Encoding (φ : BitString m → BitString n) (ψ : BitString n → BitString m)
    (H X : Pool n) (W : Pool m) (S : Pool n) (U : Pool m) : Prop where
  release : Release φ H W
  required : H ⊆ S
  target : U ⊆ transport φ W S
  supply : Supply ψ W X
  recover : S ⊆ transport ψ X U
  exact : poolCost X ≤ Nat.card H

namespace Encoding

variable (h : Encoding φ ψ H X W S U)

include h

theorem reserve (R N : ℕ) : reserveCost S R N = relative W U R N + N*Nat.card H :=
  le_antisymm ((relative_upper h.supply h.recover R N).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.exact) _))
    (relative_lower h.release h.required h.target R N)

theorem batch (N : ℕ) : batchCost S N = relative W U 0 N + N*Nat.card H :=
  by simpa only [reserve_zero] using h.reserve 0 N

theorem ordinary : poolCost S = relative W U 0 1 + Nat.card H :=
  by simpa only [batchCost_one,one_mul] using h.batch 1

theorem transfer (a b : ℕ) :
    (∃ p : SubmodPrice n b, a + Nat.card H*b ≤ p.value S) ↔
      ∃ q : SubmodPrice m b, q.value W = 0 ∧ a ≤ q.value U := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨q,hq,he⟩ := h.supply.price h.recover p
    exact ⟨q,hq,by have := Nat.mul_le_mul_right b h.exact; omega⟩
  rintro ⟨q,hq,he⟩
  have ht := h.release.lower q h.required h.target
  rw [hq,tsub_zero] at ht
  exact ⟨_,(Nat.add_le_add_right he _).trans ht⟩

end Encoding

end QGCT.Gap.Library.Background
