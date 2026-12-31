module

public import QGCT.Quantum.ResidualActivation

/-!
# Discarding dead binary gates under local assignments

Expose each disappearing signal's at most two live predecessors
inside the certificate of any original gate that used it. The
number of exposed signals at most doubles, independently of fanout.
The charge removes exactly the dead binary sites from the budget.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {π : BitString n → Prop}
    (D : Frame C A π)

variable {T : Finset (Fin C.size)}

structure Dead (T : Finset (Fin C.size)) : Prop where
  sub : T ⊆ D.live
  unused : ∀ q ∈ T, ∀ g ∈ D.live, Wire.gate q ∉ (D.form g).deps
  out : D.out ∉ T

def disclose (T : Finset (Fin C.size)) : Wire n C.size → Finset (Wire n C.size)
  | .input i => {.input i}
  | .gate h => if h ∈ T then (D.form h).deps else {.gate h}

def extra (T : Finset (Fin C.size)) : Wire n C.size → Finset (Fin n)
  | .input _ => ∅
  | .gate h => if h ∈ T then D.context h else ∅

def erased (T : Finset (Fin C.size)) (g : Fin C.size) :=
  if g ∈ D.live \ T then D.form g else .pass (.fixed false)

def importPins (T : Finset (Fin C.size)) (g : Fin C.size) :=
  D.context g ∪ (D.cause g).biUnion (D.extra T)

namespace Dead

variable {D} (H : D.Dead T)

include H

lemma untouched {g : Fin C.size} {w : Wire n C.size} (hg : g ∈ D.live)
    (hw : w ∈ (D.form g).deps) : w ∈ D.disclose T w := by
  cases w with
  | input => exact mem_singleton_self _
  | gate q =>
    have hq : q ∉ T := fun h => H.unused _ h _ hg hw
    simp [disclose,hq]

lemma gate {g q : Fin C.size} {w : Wire n C.size}
    (hw : w ∈ D.cause g) (hq : Wire.gate q ∈ D.disclose T w) :
    q ∈ D.live \ T ∧ q < g := by
  cases w with
  | input => simp [disclose] at hq
  | gate p =>
    have hp := D.earlier _ _ hw
    rw [disclose] at hq
    split at hq
    · have h := D.prior _ _ hq
      exact ⟨mem_sdiff.mpr ⟨h.1,fun ht => H.unused _ ht _ hp.1 hq⟩,h.2.trans hp.2⟩
    rename_i hn
    obtain rfl : q = p := Wire.gate.inj (mem_singleton.mp hq)
    exact ⟨mem_sdiff.mpr ⟨hp.1,hn⟩,hp.2⟩

lemma changed {x y : BitString n} {w : Wire n C.size} (px : π x) (py : π y)
    (hv : Varies x y D.active) (hx : Fixed x D.z (D.extra T w))
    (he : traceAt C x w ≠ traceAt C y w) :
    ∃ v ∈ D.disclose T w, traceAt C x v ≠ traceAt C y v := by
  cases w with
  | input => exact ⟨_,mem_singleton_self _,he⟩
  | gate q =>
    rw [disclose]
    split
    · rename_i hq
      rw [extra,ite_eq_left hq] at hx
      by_contra! h
      exact he ((D.explain _ (H.sub hq) _ px hx).symm.trans (((D.form q).congr_eval h).trans
        (D.explain _ (H.sub hq) _ py (D.fixed_other hv hx))))
    exact ⟨_,mem_singleton_self _,he⟩

end Dead

def discard (H : D.Dead T) : Frame C A π where
  active := D.active
  sub := D.sub
  live := D.live \ T
  out := D.out
  output := D.output
  keep := mem_sdiff.mpr ⟨D.keep,H.out⟩
  z := D.z
  context := D.importPins T
  free g := by
    refine disjoint_union_left.mpr ⟨D.free g,?_⟩
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨w,_,h⟩ := mem_biUnion.mp hi
    cases w with
    | input => exact notMem_empty _ h
    | gate q =>
      rw [extra] at h
      split at h
      · exact disjoint_left.mp (D.free q) h hj
      exact notMem_empty _ h
  form := D.erased T
  prior g q h := by
    rw [erased] at h
    split at h
    · rename_i hg
      exact H.gate (D.covers g h) (H.untouched (mem_sdiff.mp hg).1 h)
    exact (notMem_empty _ h).elim
  hard g h := by
    rw [erased] at h
    split at h
    · assumption
    cases h
  explain g hg x px hx := by
    rw [erased,ite_eq_left hg]
    exact D.explain _ (mem_sdiff.mp hg).1 _ px (fun _ hi => hx _ (mem_union_left _ hi))
  cause g := (D.cause g).biUnion (D.disclose T)
  earlier g q h := by
    obtain ⟨w,hw,hq⟩ := mem_biUnion.mp h
    exact H.gate hw hq
  covers g _ h := by
    rw [erased] at h
    split at h
    · rename_i hg
      exact mem_biUnion.mpr ⟨_,D.covers g h,H.untouched (mem_sdiff.mp hg).1 h⟩
    exact (notMem_empty _ h).elim
  inactive g _ x y px py hv hx he := by
    obtain ⟨w,hw,he'⟩ := D.changed px py hv (fun _ h => hx _ (mem_union_left _ h)) he
    obtain ⟨v,hv',h⟩ := H.changed px py hv
      (fun _ h => hx _ (mem_union_right _ (mem_biUnion.mpr ⟨w,hw,h⟩))) he'
    exact ⟨_,mem_biUnion.mpr ⟨w,hw,hv'⟩,h⟩

lemma discard_bounded (H : D.Dead T) (hk : D.bounded K) :
    (D.discard H).bounded (K*2) := by
  intro g
  have h (w : Wire n C.size) (_ : w ∈ D.cause g) : (D.disclose T w).card ≤ 2 := by
    cases w with
    | input => simp [disclose]
    | gate q =>
      rw [disclose]
      split
      · exact (D.form q).card_deps
      simp
  exact (Scope.Masking.Anchors.union_cost h).trans (Nat.mul_le_mul_right _ (hk g))

lemma discard_bound (H : D.Dead T) (hk : D.bounded K) (hp : D.Bound P) :
    (D.discard H).Bound (P+K*P) := by
  intro g
  have h (w : Wire n C.size) (_ : w ∈ D.cause g) : (D.extra T w).card ≤ P := by
    cases w with
    | input => simp [extra]
    | gate q =>
      rw [extra]
      split
      · exact hp q
      simp
  refine (card_union_le _ _).trans (Nat.add_le_add (hp g) ?_)
  exact (Scope.Masking.Anchors.union_cost h).trans (Nat.mul_le_mul_right _ (hk g))

lemma discard_binary (H : D.Dead T) :
    (D.discard H).binary = D.binary \ T := by
  ext g
  rw [mem_sdiff,(D.discard H).mem_binary]
  change (D.erased T g).binary = true ↔ _
  by_cases h : g ∈ D.live \ T
  · rw [erased,ite_eq_left h]
    exact ⟨fun hb => ⟨D.mem_binary.mpr hb,(mem_sdiff.mp h).2⟩,
      fun hp => D.mem_binary.mp hp.1⟩
  rw [erased,ite_eq_right h]
  exact ⟨fun he => (by cases he), fun he => (h (mem_sdiff.mpr
    ⟨D.binary_subset he.1,he.2⟩)).elim⟩

end Frame

end QGCT.Quantum.Residual
