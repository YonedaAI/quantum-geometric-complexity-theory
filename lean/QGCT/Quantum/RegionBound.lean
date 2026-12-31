module

public import QGCT.Quantum.RegionBudget

/-!
# A volume bound for arbitrary one-exit regions

An early region of size d costs almost d+1 gates. Count only gates
before or at its exit in d. The additional cost is forced even when
the exit wires may be used anywhere in the remaining circuit.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Components.Regions

variable {n t l : ℕ} {C : Circuit signature n 1} {U D H : Finset (Fin n)}
    {f : BooleanFunction n} (R : Regions C U)

lemma raw_cost (hd : Disjoint D U) {i : Fin n}
    (hm : 2 ≤ (readers C (.input i)).card)
    (hf : Disjoint (readers C (.input i)) (R.active t)) (l : ℕ) :
    2*l ≤ (R.budget t hd).cost l (.input i) := by
  have h (g : Fin C.size) (hg : g ∈ readers C (.input i)) :
      l ≤ (R.budget t hd).price l g := by
    have he : g ∉ (R.budget t hd).special := disjoint_left.mp hf hg
    rw [Budget.price,ite_eq_right he]
    split <;> omega
  have he := sum_le_sum h
  rw [sum_const,smul_eq_mul] at he
  exact (Nat.mul_le_mul_right _ hm).trans he

lemma extra_cost (hd : Disjoint D U) {i : Fin n}
    (hm : 2 ≤ (readers C (.input i)).card)
    (hf : Disjoint (readers C (.input i)) (R.active t))
    {g : Fin C.size} (hg : g ∈ readers C (.input i))
    {w : Wire n C.size} (hw : w ∈ args C g) (hnot : w ∉ (R.budget t hd).signals) (l : ℕ) :
    3*l ≤ (R.budget t hd).cost l (.input i) := by
  let B := R.budget t hd
  obtain ⟨q,hq,hqg⟩ := exists_mem_ne hm g
  have hp : l ≤ B.price l q := by
    have he : q ∉ B.special := disjoint_left.mp hf hq
    rw [Budget.price,ite_eq_right he]
    split <;> omega
  have he : g ∉ B.special := disjoint_left.mp hf hg
  have hs : B.signals ∩ args C g ⊆ (args C g).erase w :=
    fun _ h => mem_erase.mpr ⟨fun h' => hnot (h' ▸ (mem_inter.mp h).1),(mem_inter.mp h).2⟩
  have hle : (B.signals ∩ args C g).card ≤ 1 := by
    apply (card_le_card hs).trans
    rw [card_erase_of_mem hw]
    have := card_args C g
    omega
  have hx : ({q,g} : Finset _) ⊆ readers C (.input i) :=
    insert_subset hq (singleton_subset_iff.mpr hg)
  apply le_trans _ (sum_le_sum_of_subset (f := B.price l) hx)
  rw [sum_pair hqg,show B.price l g = 2*l by
    rw [Budget.price,ite_eq_right he,ite_eq_left hle]]
  omega

theorem volume_with_raw (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (ht : Access.Testable f U (2*l+1) t) (hl : 1 ≤ l) (hd : Disjoint D U)
    (hs : H ⊆ D) (hraw : ∀ i ∈ D, 2*l ≤ (R.budget t hd).cost l (.input i))
    (hex : ∀ i ∈ H, 3*l ≤ (R.budget t hd).cost l (.input i)) :
    2*l*(D.card + (R.early t).card) + l*H.card + (2*l-1)*(R.active t).card ≤
      2*l*C.size := by
  let B := R.budget t hd
  let A := D.image (Wire.input : Fin n → Wire n C.size)
  let Z := (R.tips t).image (Wire.gate : Fin C.size → Wire n C.size)
  have hdis : Disjoint A Z := by
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    simp [Z] at hw'
  have hA : (D \ H).card * (2*l) + H.card * (3*l) ≤ ∑ w ∈ A, B.cost l w := by
    unfold A
    rw [sum_image (show Set.InjOn (Wire.input : Fin n → Wire n C.size) ↑D from
      fun _ _ _ _ h => Wire.input.inj h),← sum_sdiff hs]
    have hx := sum_le_sum (fun i (hi : i ∈ D \ H) => hraw _ (mem_sdiff.mp hi).1)
    have hy := sum_le_sum hex
    rw [sum_const,smul_eq_mul] at hx hy
    exact Nat.add_le_add hx hy
  have hZ : (R.early t).card * (2*l) ≤ ∑ w ∈ Z, B.cost l w := by
    unfold Z tips
    rw [sum_image (show Set.InjOn (Wire.gate : Fin C.size → Wire n C.size)
      ↑((R.early t).image R.tip) from fun _ _ _ _ h => Wire.gate.inj h),
      sum_image (R.independent_injective hn hc ht (by omega))]
    have hz := sum_le_sum (fun _ hi => R.exit_cost hn hc ht hl hd hi)
    rwa [sum_const,smul_eq_mul] at hz
  have hu := B.total l
  change ∑ w ∈ A ∪ Z, B.cost l w ≤ (R.active t).card + (R.active t)ᶜ.card*(2*l) at hu
  rw [sum_union hdis] at hu
  have hm := card_add_card_compl (R.active t)
  rw [Fintype.card_fin] at hm
  have he : 2*l-1+1 = 2*l := by omega
  linarith only [hu,hA,hZ,congrArg (fun x => 2*l*x) (card_sdiff_add_card_eq_card hs),
    congrArg (fun x => 2*l*x) hm,congrArg (fun x => x*(R.active t).card) he]

/-- A circuit pays for the internal volume and almost one fresh
consumer per early exit, without fanout assumptions. -/
theorem volume (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (ht : Access.Testable f U (2*l+1) t) (hl : 1 ≤ l) :
    2*l*(R.early t).card + (2*l-1)*(∑ i ∈ R.early t, ((R.body i).card + 1)) ≤
      2*l*C.size := by
  have h := R.volume_with_raw (D := ∅) (H := ∅) hn hc ht hl (disjoint_empty_left U)
    Subset.rfl (by simp) (by simp)
  simpa only [card_empty,zero_add,mul_zero,add_zero,active,
    card_biUnion (R.covers_disjoint hn hc ht (by omega)),R.cover_card] using h

end QGCT.Quantum.Components.Regions
