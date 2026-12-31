module

public import QGCT.Quantum.GuardSingles

/-!
# Isolating the unique readers in the locally explained circuit

Look at the first changed live gate outside the direct readers.
Its changed predecessor witnesses a reader. A second reader would
complete a candidate triple. Controlling this unique reader with
another input would contradict the same variation argument.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components QGCT.Quantum.Scope

namespace QGCT.Quantum.Guard.Chart

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    (D : Chart C A)

variable {f : BooleanFunction n} {i : Fin n} {x y : BitString n}

lemma unique_reader (hi : i ∈ D.labels k) (hxy : ∀ j, j ≠ i → x j = y j)
    (hx : Fixed x D.z (D.pins i)) (he : sig C D.out x ≠ sig C D.out y) :
    ∃ g ∈ D.readers (.input i), (∀ r ∈ D.readers (.input i), r = g) ∧
      Fixed x D.z (D.context g) ∧ Fixed y D.z (D.context g) ∧ sig C g x ≠ sig C g y := by
  let R := D.readers (.input i)
  let Q := (D.live \ R).filter (fun q => sig C q x ≠ sig C q y)
  have ho : D.out ∉ R := fun h => (D.label_reader hi h).2.2 rfl
  have ho' : D.out ∈ Q := mem_filter.mpr ⟨mem_sdiff.mpr ⟨D.keep,ho⟩,he⟩
  let q := Q.min' ⟨_,ho'⟩
  have hq : q ∈ Q := Q.min'_mem _
  obtain ⟨ht,hne⟩ := mem_filter.mp hq
  obtain ⟨hl,hr⟩ := mem_sdiff.mp ht
  have earlier (p) (hp : p ∈ D.live) (hle : p < q) (h : sig C p x ≠ sig C p y) : p ∈ R := by
    by_contra hn
    exact (Q.min'_le p (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp,hn⟩,h⟩)).not_gt hle
  have hs : D.Shielded x y q := by
    constructor
    · intro j hj
      obtain rfl : j = i := by_contra (fun h => hj (hxy _ h))
      exact fun _ h => hx _ (mem_union_left _ h)
    intro p hp hle h a ha
    exact hx _ (mem_union_right _ (mem_biUnion.mpr ⟨_,earlier _ hp hle h,ha⟩))
  have hv : Varies x y D.active := fun j h => hxy j (ne_of_mem_of_not_mem
    (D.labels_sub k hi) h).symm
  obtain ⟨w,hw,hh⟩ := D.honest hv hs hne
  cases w with
  | input j =>
    obtain rfl : j = i := by_contra (fun h => hh (hxy _ h))
    exact (hr (mem_filter.mpr ⟨hl,hw⟩)).elim
  | gate g =>
    have h := D.prior _ _ hw
    have hg := earlier g h.1 h.2 hh
    have hg' := (mem_filter.mp hg).2
    have hb := D.clean_gate hl (fun h => D.outside hi (D.near_gate h hw hg'))
    have hs' : D.Shielded x y g :=
      ⟨hs.raw,fun r h₁ h₂ => hs.gate r h₁ (h₂.trans h.2)⟩
    have hc := D.activate hv g hs' hh
    refine ⟨g,hg,?_,hc,D.fixed_other hv hc,hh⟩
    intro r hr'
    by_contra hn
    exact D.not_triple hi (B:={g,r,q}) ⟨g,(D.label_reader hi hg).1,
      r,(D.label_reader hi hr').1,q,hb.1,Ne.symm hn,h.2.ne',
      (ne_of_mem_of_not_mem hr' hr).symm,hg',(mem_filter.mp hr').2,Or.inr hw,rfl⟩

structure Masks (k : ℕ) where
  marker : ↥(D.labels k) → Fin C.size
  reader : ∀ i, marker i ∈ D.readers (.input i.val)
  sole : ∀ i, ∀ g ∈ D.readers (.input i.val), g = marker i
  unique : Function.Injective marker
  bit : ↥(D.labels k) → Bool
  control : ∀ i x y, Fixed x D.z (D.context (marker i)) → Fixed y D.z (D.context (marker i)) →
    x i.val = bit i → y i.val = bit i → sig C (marker i) x = sig C (marker i) y

theorem masks (hb : D.Bound P) (hc : C.Computes interpretation (single f))
    (hf : Resilient f A (3*(k*P)+1)) : Nonempty (D.Masks k) := by
  have sub (i : ↥(D.labels k)) := D.labels_sub k i.property
  have get (i : ↥(D.labels k)) :
      ∃ g ∈ D.readers (.input i.val), ∀ r ∈ D.readers (.input i.val), r = g := by
    have h := D.pins_card hb i.property
    have hn : i.val ∉ D.pins i.val :=
      fun hi => disjoint_left.mp (D.pins_free _) hi (sub i)
    obtain ⟨x,y,hx,hxy,he⟩ := hf _ (D.sub (sub i)) _ hn (h.trans (Nat.le_succ _)) D.z
    obtain ⟨g,hg,hs,_⟩ := D.unique_reader i.property hxy hx (D.out_change hc he)
    exact ⟨g,hg,hs⟩
  choose g hg hs using get
  have force (i) := D.control (D.label_reader i.property (hg i)).1 (mem_filter.mp (hg i)).2
  choose b hforce using force
  refine ⟨⟨g,hg,hs,?_,b,hforce⟩⟩
  intro i j hij
  apply Subtype.ext
  by_contra hne
  have hn : i.val ∉ insert j.val (D.pins i.val) := by
    rw [mem_insert]
    exact not_or.mpr ⟨hne,fun hi => disjoint_left.mp (D.pins_free _) hi (sub i)⟩
  have hsize := (card_insert_le j.val (D.pins i.val)).trans
    (Nat.add_le_add_right (D.pins_card hb i.property) 1)
  obtain ⟨x,y,hx,hxy,he⟩ := hf _ (D.sub (sub i)) _ hn hsize (Function.update D.z j.val (b j))
  have hp : Fixed x D.z (D.pins i.val) := by
    intro p h
    have h' : p ≠ j.val := fun he => disjoint_left.mp (D.pins_free _) h (he.symm ▸ sub j)
    exact (hx p (mem_insert_of_mem h)).trans (Function.update_of_ne h' _ _)
  have hcj : x j.val = b j := by simpa using hx j.val (mem_insert_self _ _)
  obtain ⟨r,hr,_,h₁,h₂,h₃⟩ := D.unique_reader i.property hxy hp (D.out_change hc he)
  rw [(hs i r hr).trans hij] at h₁ h₂ h₃
  exact h₃ (hforce j x y h₁ h₂ hcj ((hxy _ (Ne.symm hne)).symm.trans hcj))

end QGCT.Quantum.Guard.Chart
