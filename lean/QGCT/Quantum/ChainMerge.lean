module

public import QGCT.Quantum.ChainExit

/-!
# Excluding early mergers of two chains

If the first chain reaches the second and every side exit can be
masked by fixing a few other primary variables, all joint information
has to pass through one Boolean value before a later test is read.
The three-row restriction forbids this.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Components.Chains

variable {n k t : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)} {f : BooleanFunction n}
  (R : Chains C E)

def after (j : ↥E) : Finset ↥E := univ.filter fun l => R.second j < R.second l

def early (t : ℕ) : Finset ↥E := univ.filter fun j => t < (R.after j).card

def Covered (i j : ↥E) (S : Finset ↥E) : Prop :=
  R.second i ≤ R.second j ∧
  (R.second i ≠ R.second j → ∀ p : C.Slot, C.slotWire p = .gate (R.second i) →
    p.1 = R.second j ∨ ∃ l ∈ S, p.1 = R.first l)

def maskSet (i j : ↥E) (S : Finset ↥E) : Finset (Fin n) :=
  ((S.image Subtype.val).erase i.val).erase j.val

lemma covered_output (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    {i j : ↥E} {S : Finset ↥E} (h : R.Covered i j S)
    (x y : BitString n) (hxy : ∀ p, p ≠ i.val → p ≠ j.val → x p = y p)
    (hs : ∀ p ∈ maskSet i j S, x p = R.toReaders.setting p)
    (he : traceAt C x (.gate (R.second j)) = traceAt C y (.gate (R.second j))) :
    f x = f y := by
  let U : Set (Wire n C.size) := {w |
    w = .input i.val ∨ w = .input j.val ∨ w = .gate (R.first i) ∨ w = .gate (R.first j) ∨
      (w = .gate (R.second i) ∧ R.second i ≠ R.second j)}
  have hU (p) (hp : x p ≠ y p) : Wire.input p ∈ U := by
    by_cases hpi : p = i.val
    · exact Or.inl (by rw [hpi])
    have hpj := of_not_not (show ¬p ≠ j.val from fun h => hp (hxy p hpi h))
    exact Or.inr (Or.inl (by rw [hpj]))
  have hout : C.outputs 0 ∉ U := by
    have hr := output_rank hn (R.second j)
    have h₁ := R.progression i
    have h₂ := R.progression j
    have h₃ := h.1
    rintro (h' | h' | h' | h' | ⟨h',hne⟩) <;> rw [h'] at hr <;>
      simp only [Wire.rank] at hr <;> omega
  by_contra hne
  have h' : C.eval interpretation x 0 ≠ C.eval interpretation y 0 := by
    rw [hc,hc,single_apply,single_apply]; exact hne
  obtain ⟨p,hp,ho,_,hh⟩ := escape C U hU (C.outputs 0) hout h'
  have hnj : p.1 ≠ R.second j := fun heq => hh (by rw [heq]; exact he)
  have hni : p.1 ≠ R.first i := fun heq => ho (Or.inr (Or.inr (Or.inl (congrArg Wire.gate heq))))
  have hnj' : p.1 ≠ R.first j :=
    fun heq => ho (Or.inr (Or.inr (Or.inr (Or.inl (congrArg Wire.gate heq)))))
  rcases hp with hp | hp | hp | hp | ⟨hp, hne⟩
  · exact hni (R.sole i p hp)
  · exact hnj' (R.sole j p hp)
  · have hi : p.1 = R.second i := R.gateSole i p hp
    exact ho (Or.inr (Or.inr (Or.inr (Or.inr ⟨congrArg Wire.gate hi,
      fun h => hnj (hi.trans h)⟩))))
  · exact hnj (R.gateSole j p hp)
  obtain ⟨l,hl,hl'⟩ := (h.2 hne p hp).resolve_left hnj
  have hli : l.val ≠ i.val := fun h => hni (hl'.trans (congrArg R.first (Subtype.ext h)))
  have hlj : l.val ≠ j.val := fun h => hnj' (hl'.trans (congrArg R.first (Subtype.ext h)))
  have hls := hs l.val (mem_erase.mpr ⟨hlj,mem_erase.mpr ⟨hli,mem_image_of_mem _ hl⟩⟩)
  rw [hl'] at hh
  exact hh (R.toReaders.masked l x y hls ((hxy l.val hli hlj).symm.trans hls))

theorem no_early_merge (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (ht : Switch.Testable f E k t)
    {i j : ↥E} (hne : i ≠ j) (hj : j ∈ R.early t) (S : Finset ↥E)
    (hS : S.card ≤ k) (h : R.Covered i j S) : False := by
  let L := (R.after j).image Subtype.val
  have hL : L ⊆ E := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact i.property
  have hcard : t < L.card := by
    rw [show L = (R.after j).image Subtype.val from rfl, card_image_of_injective _ Subtype.val_injective]
    exact (mem_filter.mp hj).2
  have hmi : i.val ∉ maskSet i j S := fun hm => notMem_erase _ _ (mem_erase.mp hm).2
  have hmj : j.val ∉ maskSet i j S := notMem_erase _ _
  have hmask : (maskSet i j S).card ≤ k :=
    card_erase_le.trans (card_erase_le.trans (card_image_le.trans hS))
  obtain ⟨l,hl,hl',htest⟩ := ht _ i.property _ j.property (fun h => hne (Subtype.ext h))
    _ hmi hmj hmask L hL hcard R.toReaders.setting
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hl
  refine htest.no_compression hmi hmj hl' (fun x => traceAt C x (.gate (R.second j)))
    ?_ (R.covered_output hn hc h)
  intro x y hxy
  by_contra he
  have hne' : (Wire.gate (R.second j) : Wire n C.size) ≠ .gate (R.first a) :=
    fun h => R.distinct_levels hn hc hf j a (Wire.gate.inj h)
  have hr := (R.pass a hxy (.gate (R.second j)) (by simp) hne' he).1
  have hlt : R.second j < R.second a := (mem_filter.mp ha).2
  simp only [Wire.rank] at hr
  omega

theorem second_injective (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (ht : Switch.Testable f E k t) :
    Set.InjOn R.second ↑(R.early t) := by
  intro i _ j hj he
  by_contra hne
  exact R.no_early_merge hn hc hf ht hne hj ∅ (by simp)
    ⟨he.le,fun h => (h he).elim⟩

end QGCT.Quantum.Components.Chains
