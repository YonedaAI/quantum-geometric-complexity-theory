module

public import QGCT.Quantum.CrestMixed

/-!
# Two forced terminal readers occupy both remaining sites
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {g h q u v : Fin C.size} {b : Bool} {Y : Finset (Fin C.size)}
    {T : Finset (Fin n)} {e : ℕ} {U : Finset (Fin C.size)} {r s t : Fin C.size}

open scoped Classical

namespace Mixed

variable (a : D.Mixed k P X Y T b U q u v)

include a

lemma follow (hg : g ∈ D.exits v) (ht : t ∈ D.exits g)
    (hf : D.FixedAt (8*P) T b 1 (.gate g) b) :
    t ∈ D.payments P Y T b q u v ∧ t ∉ D.frontline k X Y := by
  have hn := (mem_sdiff.mp (a.external (a.bottom hg) ht)).2
  exact ⟨a.downstream (mem_filter.mpr ⟨a.broad.earn ((safe_front (a.bottom hg)).step ht).clear
    ht hf (by decide),(exit_lt hg).trans (exit_lt ht),fun h => hn (marked_front a.labels h)⟩),hn⟩

lemma collision (hg : g ∈ D.exits v) (hh : h ∈ D.exits v) (ne : g ≠ h)
    (hf : D.FixedAt (8*P) T b 1 (.gate g) b) (hf' : D.FixedAt (8*P) T b 1 (.gate h) b)
    (ht : t ∈ D.exits g) (ht' : t ∈ D.exits h) :
    ∃ s ∈ D.payments P Y T b q u v, s ∉ D.frontline k X Y ∧ t ≠ s := by
  have hs := (safe_front (a.bottom hg)).step ht
  have hr := a.external (a.bottom hg) ht
  obtain ⟨s,h₁,h₂⟩ := a.merged hr (a.bottom hg) (a.bottom hh) ne (feeds ht) (feeds ht')
  have he : s ∈ D.exits t := mem_filter.mpr ⟨(mem_sdiff.mp h₁).1,h₂⟩
  obtain ⟨_,hp⟩ := a.toRules.two hs.clear.mass ht ht' (fun e => ne (Wire.gate.inj e.symm))
  have h₃ := hp.constant a.broad.toRules hf hf'
  have hn := (mem_sdiff.mp h₁).2
  exact ⟨s,a.downstream (mem_filter.mpr ⟨a.broad.earn (hs.step he).clear he h₃ (by decide),
    ((exit_lt hg).trans (exit_lt ht)).trans (exit_lt he),fun h => hn (marked_front a.labels h)⟩),
    hn,(exit_lt he).ne⟩

lemma full_pair (hr : r ∈ D.payments P Y T b q u v) (hd : r ∈ D.frontline k X Y)
    (hg : g ∈ D.exits v) (hh : h ∈ D.exits v) (ne : g ≠ h)
    (hf : D.FixedAt (8*P) T b 1 (.gate g) b) (hf' : D.FixedAt (8*P) T b 1 (.gate h) b) :
    False := by
  obtain ⟨t,ht⟩ := a.exit (safe_front (a.bottom hg)).clear
  obtain ⟨ht₁,ht₂⟩ := a.follow hg ht hf
  have more : ∃ s ∈ D.payments P Y T b q u v, s ∉ D.frontline k X Y ∧ t ≠ s := by
    obtain ⟨s,hs⟩ := a.exit (safe_front (a.bottom hh)).clear
    by_cases h : t = s
    · subst s
      exact a.collision hg hh ne hf hf' ht hs
    have hw := a.follow hh hs hf'
    exact ⟨s,hw.1,hw.2,h⟩
  obtain ⟨s,hs,hn,he⟩ := more
  have hsub : {r,t,s} ⊆ D.payments P Y T b q u v :=
    insert_subset hr (insert_subset ht₁ (singleton_subset_iff.mpr hs))
  have h := (card_le_card hsub).trans a.cap
  simp [he,ne_of_mem_of_not_mem hd ht₂,ne_of_mem_of_not_mem hd hn] at h

lemma two_direct (hr : r ∈ D.payments P Y T b q u v) (hd : r ∈ D.frontline k X Y)
    (hs : s ∈ D.payments P Y T b q u v) (hd' : s ∈ D.frontline k X Y) (ne : r ≠ s)
    (hg : g ∈ D.exits v) (hf : D.FixedAt (8*P) T b 1 (.gate g) b) :
    False := by
  obtain ⟨t,ht⟩ := a.exit (safe_front (a.bottom hg)).clear
  obtain ⟨ht₁,ht₂⟩ := a.follow hg ht hf
  have hsub : {r,s,t} ⊆ D.payments P Y T b q u v :=
    insert_subset hr (insert_subset hs (singleton_subset_iff.mpr ht₁))
  have h := (card_le_card hsub).trans a.cap
  simp [ne,ne_of_mem_of_not_mem hd ht₂,ne_of_mem_of_not_mem hd' ht₂] at h

lemma every_pair (hr : r ∈ D.payments P Y T b q u v) (hd : r ∈ D.frontline k X Y)
    (hg : g ∈ D.exits v) (hh : h ∈ D.exits v) (ne : g ≠ h) :
    r = g ∨ r = h := by
  by_contra! hn
  by_cases h₁ : g ∈ D.marks T
  · by_cases h₂ : h ∈ D.marks T
    · exact a.full_pair hr hd hg hh ne (a.forced hg (.inl h₁)) (a.forced hh (.inl h₂))
    exact a.two_direct hr hd (a.terminal_payment hh h₂) (a.bottom hh) hn.2 hg
      (a.forced hg (.inl h₁))
  by_cases h₂ : h ∈ D.marks T
  · exact a.two_direct hr hd (a.terminal_payment hg h₁) (a.bottom hg) hn.1 hh
      (a.forced hh (.inl h₂))
  have hsub : {r,g,h} ⊆ D.payments P Y T b q u v :=
    insert_subset hr (insert_subset (a.terminal_payment hg h₁)
      (singleton_subset_iff.mpr (a.terminal_payment hh h₂)))
  have h := (card_le_card hsub).trans a.cap
  simp [ne,hn.1,hn.2] at h

end Mixed

end QGCT.Quantum.Residual.Frame
