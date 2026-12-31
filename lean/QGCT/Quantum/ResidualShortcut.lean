module

public import QGCT.Quantum.ResidualSwap

/-!
# A joint absorption when both opposite readers use the same predecessor

This is a local replacement, so it does not assume a presentation
minimizing a global sum of ranks. The intermediate gate can be
discarded immediately if its only users are the two rewritten readers.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}

private lemma absorb (b x y w : Bool) :
    operation (!b) x (operation (!b) (operation b x y) w) = operation (!b) x w := by
  cases b <;> cases x <;> simp [operation]

lemma Rules.shortcut (a : D.Rules P X Y) (hg : D.Pair g b (.input i) p)
    (hh : D.Pair h (!b) (.gate g) w) (hr : D.Pair q (!b) (.input i) (.gate h)) :
    ∃ R Q f, D.Edit P ∅ (insert h (D.exits h)) {h} {h} (fun _ => false) q R Q f := by
  obtain ⟨R,hR,hc,htest⟩ := ((hg.value a ∅ false).join (hh.value a ∅ false)).join
    (hr.value a ∅ false)
  have ht := exit_lt hr.right
  refine ⟨R,∅,merge (!b) (.input i) w,hR,by omega,le_rfl,by simp,.pair _ _ _,
    fun h => (ht.ne' (mem_singleton.mp h)).elim,?_,?_⟩
  · intro v hv
    have eq : Wire.gate v = w := by simpa [merge_deps] using hv
    have he : Wire.gate v ∈ (D.form h).deps := by rw [eq];exact (mem_filter.mp hh.right).2
    have hp := D.prior _ _ he
    exact ⟨hp.1,hp.2.trans ht,by simpa using hp.2.ne,h,mem_insert_self _ _,he⟩
  intro x px hx he
  obtain ⟨⟨e,f⟩,t⟩ := htest x px hx he
  change sig C q x = operation (!b) _ (sig C _ x) at t
  change sig C _ x = operation (!b) (sig C g x) _ at f
  rw [merge_eval,t,f,e,absorb]

lemma Rules.depart (a : D.Rules P X Y) (hi : i ∈ D.selected k X Y)
    (hj : j ∈ D.selected k X Y)
    (hr : D.Twins i g u) (hs : D.Twins j g v)
    (hg : D.Pair g b (.input i) (.input j))
    (hh : h ∈ D.exits g) :
    ∃ q ∈ D.exits h, q ≠ u ∧ q ≠ v := by
  by_contra! hn
  have ht : D.exits h ⊆ {u,v} := by
    intro q hq
    by_cases e : q = u
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hn _ hq e)))
  obtain ⟨w,hw⟩ := a.successor hi hr hg hh
  have hz := (safe_reader hi hr.first).step hh
  have hclear (q) (hq : q ∈ insert h (D.exits h)) : D.Clear Y q := by
    rcases mem_insert.mp hq with rfl|e
    · exact hz.clear
    exact (hz.step e).clear
  have H : D.Batch P ∅ (insert h (D.exits h)) {h} {h} (fun _ => false) := by
    refine ⟨empty_subset _,fun _ e => (hclear _ e).mass,le_rfl,
      singleton_subset_iff.mpr (mem_insert_self _ _),by simp,?_,
      by simpa using hz.clear.out.symm,?_,?_⟩
    · have hc : (D.exits h).card ≤ 2 := (card_le_card ht).trans card_le_two
      rw [card_singleton]
      exact (card_insert_le _ _).trans (by omega)
    · intro r hq q he
      rw [mem_singleton.mp hq] at he
      exact mem_sdiff.mpr ⟨mem_insert_of_mem he,by simpa using (exit_lt he).ne'⟩
    intro q hq
    obtain ⟨hq,hn⟩ := mem_sdiff.mp hq
    have hq' := (mem_insert.mp hq).resolve_left (fun h => hn (mem_singleton.mpr h))
    rcases mem_insert.mp (ht hq') with eq|eq
    · subst q
      obtain ⟨t,he⟩ := a.other hi hr hg
      obtain ⟨c,hc⟩ := a.two (hclear _ hq).mass hr.second hq' (by simp)
      rw [hc.bit he] at hc
      exact a.shortcut hg hw hc
    obtain rfl := mem_singleton.mp eq
    obtain ⟨t,he⟩ := a.other hj hs hg.swap
    obtain ⟨c,hc⟩ := a.two (hclear _ hq).mass hs.second hq' (by simp)
    rw [hc.bit he] at hc
    exact a.shortcut hg.swap hw hc
  have hd : Disjoint Y (insert h (D.exits h)) :=
    disjoint_left.mpr fun _ hy e => (hclear _ e).free hy
  exact (singleton_nonempty _).ne_empty (a.pack _ _ _ _ _ H (disjoint_empty_right _) hd (by simp))

end Frame

end QGCT.Quantum.Residual
