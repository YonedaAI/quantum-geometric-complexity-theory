module

public import QGCT.Quantum.SpireFanout

/-!
# Payment for shared successors of two or three forced readers
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h q u v : Fin C.size} {w : Wire n C.size} {b : Bool}
    {Y H : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ} {f : Form (Wire n C.size)}
    {t : Fin C.size}

open scoped Classical

namespace Driven

variable (a : D.Driven k P X Y T b u)

include a

theorem count (hc : (D.exits u).card ≤ 3) :
    (D.exits u).card ≤ (D.downstream P Y T b u).card := by
  let F := D.exits u
  let H := D.downstream P Y T b u
  have he (g) (hg : g ∈ F) := a.exit (a.safe hg).clear
  let _ : Nonempty (Fin C.size) := ⟨u⟩
  choose! f hf using (show ∀ g ∈ F, ∃ q, q ∈ D.exits g from he)
  by_contra! hn
  change H.card < F.card at hn
  have collide : ∃ g ∈ F, ∃ h ∈ F, g ≠ h ∧ f g = f h := by
    by_contra! h
    apply hn.not_ge
    apply card_le_card_of_injOn f (fun g hg => a.leaves hg (hf _ hg))
    exact fun i hi j hj e => by_contra fun ne => h i hi j hj ne e
  obtain ⟨g,hg,h,hh,ne,eq⟩ := collide
  let q := f h
  have hq : q ∈ D.exits g := by unfold q;rw [← eq];exact hf _ hg
  have hq' : q ∈ D.exits h := hf _ hh
  have hsafe := (a.safe hg).step hq
  have hr := a.external (a.front hg) hq
  obtain ⟨v,hv,hedge⟩ := a.merged hr (a.front hg) (a.front hh) ne (feeds hq) (feeds hq')
  have hvq : v ∈ D.exits q := mem_filter.mpr ⟨(mem_sdiff.mp hv).1,hedge⟩
  obtain ⟨_,hp⟩ := a.two hsafe.clear.mass hq hq' (fun e => ne (Wire.gate.inj e.symm))
  have hf₁ := hp.constant a.toRules (a.forcing _ hg) (a.forcing _ hh)
  have huq := (exit_lt hg).trans (exit_lt hq)
  have hqv := exit_lt hvq
  have hs : {q,v} ⊆ H := insert_subset (a.leaves hg hq) (singleton_subset_iff.mpr
    (mem_filter.mpr ⟨a.earn (hsafe.step hvq).clear hvq hf₁ (by decide),huq.trans hqv,
      fun h => (mem_sdiff.mp hv).2 (marked_front a.targets h)⟩))
  change F.card ≤ 3 at hc
  have heq := eq_of_subset_of_card_le hs (by rw [card_pair hqv.ne];omega)
  have ht : ∃ t ∈ F, t ≠ g ∧ t ≠ h := by
    by_contra! h'
    have hm : F ⊆ {g,h} := by
      intro t ht
      by_cases eq : t = g
      · exact mem_insert.mpr (Or.inl eq)
      exact mem_insert_of_mem (mem_singleton.mpr (h' _ ht eq))
    have ht := (card_le_card hm).trans card_le_two
    rw [← heq,card_pair hqv.ne] at hn
    omega
  obtain ⟨t,ht,ng,nh⟩ := ht
  have hft : f t ∈ H := a.leaves ht (hf _ ht)
  have hnq : f t ≠ q := by
    intro e
    have hh := feeds (hf _ ht)
    rw [e,hp.deps] at hh
    simp [ng,nh] at hh
  rw [← heq] at hft
  have hv' : v ∈ D.exits t := (mem_singleton.mp ((mem_insert.mp hft).resolve_left hnq)) ▸ hf _ ht
  have hne : q ≠ t := fun e => (mem_sdiff.mp hr).2 (e.symm ▸ a.front ht)
  obtain ⟨_,hc⟩ := a.two (hsafe.step hvq).clear.mass hvq hv'
    (fun e => hne (Wire.gate.inj e.symm))
  have hfx := hc.constant a.toRules hf₁ (a.forcing _ ht)
  obtain ⟨w,hw,hvw⟩ := a.continues (hsafe.step hvq).shorter (huq.trans hqv) hfx
  have hm : w ∈ H := hw
  rw [← heq] at hm
  simp [hvw.ne',(hqv.trans hvw).ne'] at hm

end Driven

end QGCT.Quantum.Residual.Frame
