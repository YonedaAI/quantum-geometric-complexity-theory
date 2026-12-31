module

public import QGCT.Quantum.ResidualCharge

/-!
# The earliest changed surviving gate is a formal reader
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A T : Finset (Fin n)}
    {π : BitString n → Prop} (D : Frame C A π) {i j : Fin n} {x y : BitString n} {g : Fin C.size}

open scoped Classical

def locks (i : Fin n) := D.shield (.input i)

lemma locked_free (i : Fin n) : Disjoint (D.locks i) D.active := D.shield_free

lemma lock_cost (hb : D.Bound P) (hi : D.expense (.input i) ≤ k) :
    (D.locks i).card ≤ k*P :=
  (D.shield_card hb _).trans (Nat.mul_le_mul_right _ hi)

lemma earliestOn (px : π x) (py : π y) (hs : T ⊆ D.active) (hv : Varies x y T) (hx : ∀ i ∈ T, Fixed x D.z (D.locks i))
    (hg : g ∈ D.live) (he : sig C g x ≠ sig C g y) :
    ∃ i ∈ T, ∃ q ∈ D.readers (.input i), q ≤ g ∧ Fixed x D.z (D.context q) ∧
      Fixed y D.z (D.context q) ∧ sig C q x ≠ sig C q y := by
  let Q := D.live.filter fun q => sig C q x ≠ sig C q y
  have hm : g ∈ Q := mem_filter.mpr ⟨hg,he⟩
  let q := Q.min' ⟨g,hm⟩
  have hq : q ∈ Q := Q.min'_mem _
  obtain ⟨hl,hne⟩ := mem_filter.mp hq
  have before (v) (h : v ∈ D.live) (ho : v < q) (hn : sig C v x ≠ sig C v y) : False :=
    (Q.min'_le v (mem_filter.mpr ⟨h,hn⟩)).not_gt ho
  have hp : D.Shielded x y q :=
    ⟨fun i hi => hx _ (by_contra fun hn => hi (hv i hn)),
      fun _ ht ho hn => (before _ ht ho hn).elim⟩
  have hvar : Varies x y D.active := fun _ h => hv _ (fun e => h (hs e))
  obtain ⟨w,hw,hh⟩ := D.honest px py hvar hl hp hne
  cases w with
  | input i =>
    have hm' := D.activate px py hvar _ hp hne
    exact ⟨i,by_contra fun h => hh (hv _ h),q,mem_filter.mpr ⟨hl,hw⟩,Q.min'_le _ hm,
      hm',D.fixed_other hvar hm',hne⟩
  | gate v =>
    have h := D.prior _ _ hw
    exact (before v h.1 h.2 hh).elim

def solo (k : ℕ) := D.active.filter fun i =>
  D.expense (.input i) ≤ k ∧ ∃ g ∈ D.binary, D.readers (.input i) = {g}

def marker (i : Fin n) :=
  if h : (D.readers (.input i)).Nonempty then (D.readers (.input i)).min' h else D.out

lemma solo_sub (k : ℕ) : D.solo k ⊆ D.active := filter_subset _ _

lemma solo_cap (hi : i ∈ D.solo k) : D.expense (.input i) ≤ k := (mem_filter.mp hi).2.1

lemma solo_spec (hi : i ∈ D.solo k) :
    D.marker i ∈ D.binary ∧ D.readers (.input i) = {D.marker i} := by
  obtain ⟨g,hg,he⟩ := (mem_filter.mp hi).2.2
  simpa [marker,he] using hg

lemma solo_read (hi : i ∈ D.solo k) :
    D.marker i ∈ D.readers (.input i) := (D.solo_spec hi).2.symm ▸ mem_singleton_self _

lemma singleton_changeOn (px : π x) (py : π y) (hi : i ∈ D.solo k)
    (hv : Varies x y {i}) (hx : Fixed x D.z (D.locks i))
    (he : sig C D.out x ≠ sig C D.out y) :
    Fixed x D.z (D.context (D.marker i)) ∧ Fixed y D.z (D.context (D.marker i)) ∧
      sig C (D.marker i) x ≠ sig C (D.marker i) y := by
  obtain ⟨j,hj,q,hq,_,h⟩ := D.earliestOn px py (singleton_subset_iff.mpr (D.solo_sub _ hi))
    hv (by simpa using hx) D.keep he
  rw [mem_singleton.mp hj,(D.solo_spec hi).2] at hq
  exact (mem_singleton.mp hq) ▸ h

lemma delayedOn (px : π x) (py : π y) (ht : T ⊆ D.solo k) (hv : Varies x y T)
    (hx : ∀ i ∈ T, Fixed x D.z (D.locks i))
    (hg : g ∈ D.live) (hl : ∀ i ∈ T, g < D.marker i) : sig C g x = sig C g y := by
  by_contra h
  obtain ⟨i,hi,q,hq,hle,_⟩ := D.earliestOn px py (ht.trans (D.solo_sub _)) hv hx hg h
  rw [(D.solo_spec (ht hi)).2] at hq
  exact (hl i hi).not_ge ((mem_singleton.mp hq) ▸ hle)

variable (D : Frame C A (fun _ => True))

lemma earliest (hs : T ⊆ D.active) (hv : Varies x y T) (hx : ∀ i ∈ T, Fixed x D.z (D.locks i))
    (hg : g ∈ D.live) (he : sig C g x ≠ sig C g y) :
    ∃ i ∈ T, ∃ q ∈ D.readers (.input i), q ≤ g ∧ Fixed x D.z (D.context q) ∧
      Fixed y D.z (D.context q) ∧ sig C q x ≠ sig C q y :=
  D.earliestOn trivial trivial hs hv hx hg he

lemma singleton_change (hi : i ∈ D.solo k)
    (hv : Varies x y {i}) (hx : Fixed x D.z (D.locks i))
    (he : sig C D.out x ≠ sig C D.out y) :
    Fixed x D.z (D.context (D.marker i)) ∧ Fixed y D.z (D.context (D.marker i)) ∧
      sig C (D.marker i) x ≠ sig C (D.marker i) y :=
  D.singleton_changeOn trivial trivial hi hv hx he

lemma delayed (ht : T ⊆ D.solo k) (hv : Varies x y T)
    (hx : ∀ i ∈ T, Fixed x D.z (D.locks i))
    (hg : g ∈ D.live) (hl : ∀ i ∈ T, g < D.marker i) : sig C g x = sig C g y :=
  D.delayedOn trivial trivial ht hv hx hg hl

lemma marked_distinct {f : BooleanFunction n}
    (hc : C.Computes interpretation (single f)) (hb : D.Bound P)
    (hf : Resilient f A (k*P+1)) : Set.InjOn D.marker ↑(D.solo k) := by
  intro i hi j hj he
  have hi' := D.solo_sub k hi
  have hj' := D.solo_sub k hj
  by_contra hne
  have hn : i ∉ insert j (D.locks i) :=
    fun h => ((mem_insert.mp h).elim hne (fun h' => disjoint_left.mp (D.locked_free _) h' hi'))
  have hs := (card_insert_le j (D.locks i)).trans
    (Nat.add_le_add_right (D.lock_cost hb (D.solo_cap hi)) 1)
  obtain ⟨b,hb'⟩ := D.control (D.solo_spec hj).1 (mem_filter.mp (D.solo_read hj)).2
  obtain ⟨u,v,hu,hxy,hf'⟩ := hf _ (D.sub hi') _ hn hs (Function.update D.z j b)
  have hx : Fixed u D.z (D.locks i) := by
    intro r hr
    have hrj := ne_of_mem_of_not_mem hr (fun h => disjoint_left.mp (D.locked_free _) h hj')
    exact (hu r (mem_insert_of_mem hr)).trans (Function.update_of_ne hrj _ _)
  have hcj : u j = b := by simpa using hu j (mem_insert_self _ _)
  obtain ⟨h₁,h₂,h₃⟩ := D.singleton_change hi (fun _ h => hxy _ (by simpa using h))
    hx (D.out_change hc hf')
  rw [he] at h₁ h₂ h₃
  exact h₃ (hb' u v trivial trivial h₁ h₂ hcj ((hxy _ (Ne.symm hne)).symm.trans hcj))

end Frame

end QGCT.Quantum.Residual
