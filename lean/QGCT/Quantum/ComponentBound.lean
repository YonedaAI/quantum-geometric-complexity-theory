module

public import QGCT.Quantum.GateReaders

/-!
# The cost of single-reader inputs

Each color except the output color needs more than k distinct exits.
Otherwise, fixing the corresponding single-reader inputs blocks every
exit at once, erasing dependence on a variable carried by the color.
The exit sets are disjoint because a gate has at most one other argument.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Components.Readers

variable {n k : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)} {f : BooleanFunction n}
  (R : Readers C E) (c : Wire n C.size → Wire n C.size)

def exits (u : Wire n C.size) : Finset ↥E := univ.filter fun j => c (R.other j) = u

lemma sum_exits : (∑ u, (R.exits c u).card) = E.card := by
  have h := sum_fiberwise univ (fun j => c (R.other j)) (fun _ => 1 : ↥E → ℕ)
  simpa [exits] using h

theorem many_exits (hc : C.Computes interpretation (single f)) (hf : Resilient f E k)
    (hk : 1 ≤ k) (he : 1 < E.card) (hu : Uniform C R.markedᶜ c)
    {u : Wire n C.size} (hm : u ∈ colors (C := C) R.marked c)
    (hout : u ≠ c (C.outputs 0)) : k < (R.exits c u).card := by
  obtain ⟨g, hg, hg'⟩ := mem_image.mp hm
  obtain ⟨i, _, rfl⟩ := mem_image.mp hg
  by_contra! h
  let S := ((R.exits c u).image Subtype.val).erase i.val
  have hs : S.card ≤ k := card_erase_le.trans (card_image_le.trans h)
  obtain ⟨x,y,hx,hxy,hne⟩ := hf i.val i.property S (notMem_erase _ _) hs R.setting
  obtain ⟨g, hg⟩ := Unbranched.output_gate hc (hf.mono hk) he
  have heval : C.eval interpretation x 0 = C.eval interpretation y 0 := by
    refine C.program.wire_induction
      (P := fun w => c w ≠ u → w ≠ .input i.val →
        C.program.trace interpretation x w = C.program.trace interpretation y w)
      (fun j _ hj => hxy j (fun h => hj (by rw [h]))) ?_ (C.outputs 0)
      hout.symm (by rw [hg]; simp)
    intro l ih hl _
    have harg (a : Fin (signature.Arity (C.program.lines l).op)) :
        (C.program.lines l).wires a ≠ .input i.val := by
      intro ha
      exact hl ((congrArg (fun g => c (.gate g)) (R.eq_marker i l a ha)).trans hg')
    by_cases hm : l ∈ R.marked
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hm
      have hji : j.val ≠ i.val := fun h => hl ((congrArg (fun t => c (.gate (R.marker t)))
        (Subtype.ext h)).trans hg')
      by_cases hj : c (R.other j) = u
      · have hjs : j.val ∈ S := mem_erase.mpr ⟨hji, mem_image_of_mem _ (mem_filter.mpr
          ⟨mem_univ _, hj⟩)⟩
        exact R.masked j x y (hx _ hjs) ((hxy _ hji).symm.trans (hx _ hjs))
      rw [C.program.trace_gate, C.program.trace_gate]
      apply congrArg
      funext a
      rcases R.argument j a with ha | ha
      · rw [ha]
        exact hxy _ hji
      · exact ih a (by rw [ha]; exact hj) (harg a)
    rw [C.program.trace_gate, C.program.trace_gate]
    apply congrArg
    funext a
    exact ih a (by rw [hu _ (mem_compl.mpr hm)]; exact hl) (harg a)
  rw [hc, hc, single_apply, single_apply] at heval
  exact hne heval

theorem colors_bound (hc : C.Computes interpretation (single f)) (hf : Resilient f E k)
    (hk : 1 ≤ k) (he : 1 < E.card) (hu : Uniform C R.markedᶜ c) :
    (k+1) * (colors (C := C) R.marked c).card ≤ E.card + (k+1) := by
  let L := colors (C := C) R.marked c
  let M := L.erase (c (C.outputs 0))
  have hsum : (k+1) * M.card ≤ E.card := by
    calc
      _ = ∑ _ ∈ M, (k+1) := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ M, (R.exits c u).card := sum_le_sum fun u hu' =>
        R.many_exits c hc hf hk he hu (mem_erase.mp hu').2 (mem_erase.mp hu').1
      _ ≤ ∑ u, (R.exits c u).card := sum_le_sum_of_subset (subset_univ _)
      _ = _ := R.sum_exits c
  have hcard : L.card ≤ M.card + 1 := by
    by_cases h : c (C.outputs 0) ∈ L
    · unfold M
      rw [card_erase_of_mem h]
      omega
    · simp [M, erase_eq_of_notMem h]
  exact (Nat.mul_le_mul_left _ hcard).trans (by rw [Nat.mul_add, Nat.mul_one]; omega)

theorem size_bound (hc : C.Computes interpretation (single f)) (hf : Resilient f E k)
    (hk : 1 ≤ k) (he : 1 < E.card) (R : Readers C E) :
    (k+1) * (2 * E.card) ≤ (k+1) * (C.size + 1) + E.card := by
  obtain ⟨c, hu, h⟩ := paint C R.marked R.markedᶜ disjoint_compl_right
  have hcl := R.colors_bound c hc hf hk he hu
  have hmk := R.card_marked hc (hf.mono hk) he
  have hsum := card_add_card_compl R.marked
  rw [Fintype.card_fin] at hsum
  have he' : 2 * E.card ≤ C.size + (colors (C := C) R.marked c).card := by omega
  apply (Nat.mul_le_mul_left _ he').trans
  rw [Nat.mul_add, Nat.mul_add _ C.size 1, Nat.mul_one]
  omega

end QGCT.Quantum.Components.Readers
