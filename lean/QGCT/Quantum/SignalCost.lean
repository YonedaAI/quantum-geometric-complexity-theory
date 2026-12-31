module

public import QGCT.Quantum.SignalLevels

/-!
# Paying for an early signal

An undercharged wire would have few consumers, all but possibly one in
the first two levels. Fix the first readers it reaches and prescribe
the second signals it reaches. If there is any outside consumer, its
second argument is itself a signal whose value can also be prescribed.
The independent patterns force a change in spite of all these settings.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Components.Levels

variable {n t l : ℕ} {C : Circuit signature n 1} {U E D : Finset (Fin n)}
  {f : BooleanFunction n} (V : Levels C E U D t)

theorem early_cost (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f U 1) (ht : Access.Testable f E (2*l+1) t)
    (hu : 1 < U.card) (hl : 1 ≤ l) {i : ↥E} (hi : i ∈ V.R.early t) :
    2*l ≤ V.budget.cost l (.gate (V.R.second i)) := by
  classical
  by_contra! hlow
  obtain ⟨hc₀,v,b,hv⟩ := V.budget.underpaid hl hlow
  let G := readers C (Wire.gate (V.R.second i))
  let Y := univ.filter fun j : ↥U => V.F.marker j ∈ G
  let B := (V.R.early t).filter fun j => V.R.second j ∈ G
  let J := (V.R.early t).filter fun j => Wire.gate (V.R.second j) = v
  let K := D.filter fun j => Wire.input j = v
  let P := insert i (B ∪ J)
  let S := (Y.image Subtype.val ∪ K) \ P.image Subtype.val
  let z (e : Fin n) := if e ∈ U then V.F.setting e else b
  have he : Resilient f E 1 := fun j hj => hf j (V.subset hj)
  have hin := V.R.independent_injective hn hc he ht (by omega)
  have hy : Y.card ≤ G.card := card_le_card_of_injOn V.F.marker
    (fun _ h => (mem_filter.mp h).2) (V.F.marker_injective hc hf hu).injOn
  have hb : B.card ≤ G.card := card_le_card_of_injOn V.R.second
    (fun _ h => (mem_filter.mp h).2)
    (fun _ h _ h' e => hin (mem_filter.mp h).1 (mem_filter.mp h').1 e)
  have hj : J.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha a' ha'
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    obtain ⟨ha',he'⟩ := mem_filter.mp ha'
    exact hin ha ha' (Wire.gate.inj (he.trans he'.symm))
  have hk : K.card ≤ 1 := card_le_one.mpr fun _ h _ h' =>
    Wire.input.inj ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
  have hp : P.card ≤ 2*l+1 := by
    have h := card_insert_le i (B ∪ J)
    have := card_union_le B J
    change G.card < _ at hc₀
    unfold P
    omega
  have hS : S.card ≤ 2*l+1 := by
    apply (card_le_card sdiff_subset).trans
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add card_image_le (le_refl K.card)).trans
    change G.card < _ at hc₀
    omega
  have hP : P ⊆ V.R.early t := insert_subset hi
    (union_subset (filter_subset _ _) (filter_subset _ _))
  have hs (j) (hj : j ∈ P) : j.val ∉ S :=
    fun h => (mem_sdiff.mp h).2 (mem_image_of_mem _ hj)
  obtain ⟨x,y,p,hr,hchange,hex,hfix,hval⟩ := V.R.expose hn hc he ht hP hp hs hS
    (mem_insert_self _ _) z b
  have hg : p.1 ∈ G := mem_filter.mpr ⟨mem_univ _,hr ▸ slot_in p⟩
  have hns : p.1 ∉ V.budget.special := by
    intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨j,_,hj⟩ := mem_image.mp h
      have hY : j ∈ Y := mem_filter.mpr ⟨mem_univ _,hj.symm ▸ hg⟩
      have hjs : j.val ∈ S := by
        refine mem_sdiff.mpr ⟨mem_union_left _ (mem_image_of_mem _ hY),?_⟩
        intro hj'
        obtain ⟨u,hu,he⟩ := mem_image.mp hj'
        have hslot : C.slotWire (V.R.slot u) = .input j.val :=
          (V.R.source u).trans (congrArg Wire.input he)
        exact (hex u hu).1 (hj.symm.trans (V.F.sole j _ hslot).symm)
      have hxy := hfix _ hjs
      simp only [z,ite_eq_left j.property] at hxy
      rw [← hj] at hchange
      exact hchange (V.F.masked _ _ _ hxy.1 hxy.2)
    · obtain ⟨j,hj,hj'⟩ := mem_image.mp h
      have hB : j ∈ B := mem_filter.mpr ⟨hj,hj'.symm ▸ hg⟩
      exact (hex j (mem_insert_of_mem (mem_union_left _ hB))).2 hj'.symm
  obtain ⟨hmem,hne,hforce⟩ := hv p.1 hg hns
  apply hchange
  have hxy : traceAt C x v = b ∧ traceAt C y v = b := by
    rcases mem_union.mp hmem with h | h
    · obtain ⟨j,hj,heq⟩ := mem_image.mp h
      have hju := disjoint_left.mp V.separate hj
      have hjs : j ∈ S := by
        refine mem_sdiff.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨hj,heq⟩),?_⟩
        intro hm
        obtain ⟨q,_,he⟩ := mem_image.mp hm
        exact hju (he ▸ V.subset q.property)
      rw [← heq]
      simpa [z,hju,traceAt] using hfix _ hjs
    · obtain ⟨g,hg,heq⟩ := mem_image.mp h
      obtain ⟨j,hj,heq'⟩ := mem_image.mp hg
      have he : Wire.gate (V.R.second j) = v := (congrArg Wire.gate heq').trans heq
      have hJ : j ∈ J := mem_filter.mpr ⟨hj,he⟩
      rw [← he]
      exact hval j (mem_insert_of_mem (mem_union_right _ hJ))
        (fun hj => hne (he.symm.trans (congrArg (fun i => Wire.gate (V.R.second i)) hj)))
  exact hforce x y hxy.1 hxy.2

theorem size_bound (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f U 1) (ht : Access.Testable f E (2*l+1) t)
    (he : 1 < E.card) (hl : 1 ≤ l) (V : Levels C E U D t) :
    2*l*(D.card + U.card + 2*E.card) ≤ 2*l*(C.size + 2*(t+2)) + U.card + E.card := by
  have hu := he.trans_le (card_le_card V.subset)
  have hf' : Resilient f E 1 := fun i hi => hf i (V.subset hi)
  have hcost (w) (hw : w ∈ V.budget.signals) : 2*l ≤ V.budget.cost l w := by
    rcases mem_union.mp hw with h | h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact V.raw_cost l hi
    · obtain ⟨g,hg,rfl⟩ := mem_image.mp h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
      exact V.early_cost hn hc hf ht hu hl hi
  have htotal := (sum_le_sum hcost).trans (V.budget.total l)
  have hj : (V.R.level t).card = (V.R.early t).card :=
    card_image_of_injOn (V.R.independent_injective hn hc hf' ht (by omega))
  have hs : V.budget.signals.card = D.card + (V.R.early t).card := by
    have hd : Disjoint (D.image (Wire.input : Fin n → Wire n C.size))
        ((V.R.level t).image Wire.gate) := by
      apply disjoint_left.mpr
      intro w hw hw'
      obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      simp at hw'
    simp only [budget,card_union_of_disjoint hd,
      card_image_of_injective _ (show Function.Injective (Wire.input : Fin n → Wire n C.size)
        from fun _ _ h => Wire.input.inj h),
      card_image_of_injective _ (show Function.Injective (Wire.gate : Fin C.size → Wire n C.size)
        from fun _ _ h => Wire.gate.inj h),hj]
  have hu' : V.budget.special.card = U.card + (V.R.early t).card := by
    rw [budget,card_union_of_disjoint V.distinct,V.F.card_marked hc hf hu,hj]
  rw [sum_const,smul_eq_mul,hs,hu'] at htotal
  have hsum := card_add_card_compl V.budget.special
  rw [hu',Fintype.card_fin] at hsum
  have hupp : (V.R.early t).card ≤ E.card := (card_le_univ _).trans_eq (Fintype.card_coe _)
  have hb := V.R.early_card hc hf' he t
  linarith only [htotal,hupp,Nat.mul_le_mul_left (4*l) hb,
    congrArg (fun x => 2*l*x) hsum]

end QGCT.Quantum.Components.Levels
