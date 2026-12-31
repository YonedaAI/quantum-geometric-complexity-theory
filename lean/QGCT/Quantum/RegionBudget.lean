module

public import QGCT.Quantum.RegionSignals

/-!
# Extra gates required to read independent exit signals

Give a small price to readers inside an early region. An exit below
budget has few readers. Freeze the exits of all regions it enters.
At most one reader outside those regions can remain, and its other
argument can be fixed to a controlling value. Independent variation
of the original exit contradicts this conclusion.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Components.Regions

variable {n t l : ℕ} {C : Circuit signature n 1} {U D : Finset (Fin n)}
    {f : BooleanFunction n} (R : Regions C U)

def tips (t : ℕ) := (R.early t).image R.tip

def active (t : ℕ) := (R.early t).biUnion R.cover

def budget (t : ℕ) (hd : Disjoint D U) : Budget C where
  special := R.active t
  signals := D.image Wire.input ∪ (R.tips t).image Wire.gate
  used := by
    intro g hg
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hg
    obtain ⟨w,hw,hin⟩ := R.attached _ _ hi
    refine ⟨w,hw,?_⟩
    rcases hin with h | ⟨g',hg',h⟩
    · subst w
      simp [disjoint_right.mp hd i.property]
    subst w
    intro hm
    rcases mem_union.mp hm with h | h
    · simp at h
    obtain ⟨q,hq,he⟩ := mem_image.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    exact R.outside j i (Wire.gate.inj he ▸ hg')

lemma entered_card (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (ht : Access.Testable f U (2*l+1) t) (hl : 1 ≤ l) (G : Finset (Fin C.size)) :
    ((R.early t).filter fun j => ∃ g ∈ G, g ∈ R.cover j).card ≤ G.card := by
  classical
  let B := (R.early t).filter fun j => ∃ g ∈ G, g ∈ R.cover j
  choose pick hp ha using fun j : ↥B => (mem_filter.mp j.property).2
  have hinj : Function.Injective pick := by
    intro i j hij
    apply Subtype.ext
    by_contra h
    exact disjoint_left.mp (R.covers_disjoint hn hc ht (by omega)
      (mem_filter.mp i.property).1 (mem_filter.mp j.property).1 h)
      (ha i) (hij.symm ▸ ha j)
  have hsub : univ.image pick ⊆ G := image_subset_iff.mpr fun i _ => hp i
  have := card_le_card hsub
  rwa [card_image_of_injective _ hinj,card_univ,Fintype.card_coe] at this

theorem exit_cost (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (ht : Access.Testable f U (2*l+1) t) (hl : 1 ≤ l) (hd : Disjoint D U)
    {i : ↥U} (hi : i ∈ R.early t) :
    2*l ≤ (R.budget t hd).cost l (.gate (R.tip i)) := by
  classical
  by_contra! hlow
  obtain ⟨hc₀,v,b,hv⟩ := (R.budget t hd).underpaid hl hlow
  let G := readers C (Wire.gate (R.tip i))
  let B := (R.early t).filter fun j => ∃ g ∈ G, g ∈ R.cover j
  let J := (R.early t).filter fun j => Wire.gate (R.tip j) = v
  let K := D.filter fun j => Wire.input j = v
  let P := insert i (B ∪ J)
  have hb : B.card ≤ G.card := R.entered_card hn hc ht hl G
  have hj : J.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha a' ha'
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    obtain ⟨ha',he'⟩ := mem_filter.mp ha'
    exact R.independent_injective hn hc ht (by omega) ha ha' (Wire.gate.inj (he.trans he'.symm))
  have hk : K.card ≤ 1 := card_le_one.mpr fun _ h _ h' =>
    Wire.input.inj ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
  have hp : P.card ≤ 2*l+1 := by
    have h := card_insert_le i (B ∪ J)
    have := card_union_le B J
    change G.card < _ at hc₀
    unfold P
    omega
  have hP : P ⊆ R.early t := insert_subset hi
    (union_subset (filter_subset _ _) (filter_subset _ _))
  have hs (j) (_ : j ∈ P) : j.val ∉ K :=
    fun h => disjoint_left.mp hd (mem_filter.mp h).1 j.property
  obtain ⟨x,y,p,hr,hchange,hex,hfix,hval⟩ := R.expose hn hc ht hP hp hs
    (by omega) (mem_insert_self _ _) (fun _ => b) b
  have hg : p.1 ∈ G := mem_filter.mpr ⟨mem_univ _,hr ▸ slot_in p⟩
  have hns : p.1 ∉ (R.budget t hd).special := by
    intro h
    obtain ⟨j,hj,he⟩ := mem_biUnion.mp h
    have hB : j ∈ B := mem_filter.mpr ⟨hj,_,hg,he⟩
    exact hex j (mem_insert_of_mem (mem_union_left _ hB)) he
  obtain ⟨hmem,hne,hforce⟩ := hv p.1 hg hns
  apply hchange
  have hxy : traceAt C x v = b ∧ traceAt C y v = b := by
    rcases mem_union.mp hmem with h | h
    · obtain ⟨j,hj,heq⟩ := mem_image.mp h
      rw [← heq]
      simpa [traceAt] using hfix j (mem_filter.mpr ⟨hj,heq⟩)
    obtain ⟨g,hg,heq⟩ := mem_image.mp h
    obtain ⟨j,hj,heq'⟩ := mem_image.mp hg
    have he : Wire.gate (R.tip j) = v := (congrArg Wire.gate heq').trans heq
    have hJ : j ∈ J := mem_filter.mpr ⟨hj,he⟩
    rw [← he]
    exact hval j (mem_insert_of_mem (mem_union_right _ hJ))
      (fun hj => hne (he.symm.trans (congrArg (fun i => Wire.gate (R.tip i)) hj)))
  exact hforce x y hxy.1 hxy.2

end QGCT.Quantum.Components.Regions
