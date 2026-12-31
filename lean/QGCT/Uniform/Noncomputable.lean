module

public import QGCT.Uniform.Palette

/-!
# A three-color obstruction to computability of the universal swap

No computable function can realize the permutation even on an infinite
decidable union of its complete orbits. On such a set, pulling back the
three explicit E colors through the swap already yields an undecidable
restriction. The proof needs no computable bound on a convergence rate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM Set Filter

namespace QGCT.Uniform

theorem decidable_preimage {A : Set Word} {g : Word → Word}
    (ha : IsDecidable A encBits) (hg : IsComputable g encBits encBits) :
    IsDecidable (g ⁻¹' A) encBits := by
  obtain ⟨f,hf,h⟩ := ha.exists_isComputable
  exact isDecidable_iff.mpr ⟨_,hf.comp hg,fun x => h (g x)⟩

theorem missing_color {I : Type} [Fintype I] {m : ℕ}
    (h : Fintype.card I < m) (w : I → Word) :
    ∃ i : Fin m, ∀ j, w j ∉ Palette.cell m i := by
  let f : I → Fin m := fun j =>
    ⟨Palette.color m (w j),Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) h)⟩
  by_contra! hn
  have hs : Function.Surjective f := by
    intro i
    obtain ⟨j,hj⟩ := hn i
    exact ⟨j,Fin.ext hj⟩
  exact h.not_ge (by simpa using Fintype.card_le_of_surjective f hs)

namespace Universal

variable (U : Universal) {S : Set Word}

theorem invariant (hd : IsDecidable S encBits)
    (hi : ∀ x, swap U.pair x ∈ S ↔ x ∈ S) : S ∈ P encBits :=
  (U.in_P_iff hd).mpr ((swap_cofinite_iff U.pair (P := (· ∈ S))).mp
    (Eventually.of_forall hi))

theorem undecidable_patch (hs : IsDecidable S encBits) (hinf : S.Infinite)
    (hi : ∀ x, swap U.pair x ∈ S ↔ x ∈ S) :
    ∃ i : Fin 3, ¬ IsDecidable (S ∩ (swap U.pair ⁻¹' Palette.cell 3 i)) encBits := by
  by_contra! h
  let B (i : Fin 3) := S ∩ (Palette.cell 3 i)ᶜ ∩ (S ∩ (swap U.pair ⁻¹' Palette.cell 3 i))ᶜ
  have hf (i : Fin 3) : (B i).Finite := by
    have hp : B i ∈ P encBits := by
      refine U.invariant ((hs.inter (Palette.cell_decidable 3 i).compl).inter (h i).compl) ?_
      intro x
      simp only [B,mem_inter_iff,mem_compl_iff,mem_preimage,swap_twice,hi]
      tauto
    by_contra hn
    obtain ⟨x,hx,hc⟩ := Palette.hit i.isLt hp hn
    exact hx.1.2 hc
  apply hinf
  refine (Set.finite_iUnion hf).subset ?_
  intro x hx
  obtain ⟨i,hi⟩ := missing_color (m := 3) (I := Bool) (by decide)
    (fun b => if b then swap U.pair x else x)
  exact Set.mem_iUnion.mpr ⟨i,⟨hx,hi false⟩,fun h' => hi true h'.2⟩

theorem no_computable_patch (hs : IsDecidable S encBits) (hinf : S.Infinite)
    (hi : ∀ x, swap U.pair x ∈ S ↔ x ∈ S) {g : Word → Word}
    (hg : IsComputable g encBits encBits) (he : ∀ x ∈ S, g x = swap U.pair x) : False := by
  obtain ⟨i,hi⟩ := U.undecidable_patch hs hinf hi
  have hh : S ∩ (swap U.pair ⁻¹' Palette.cell 3 i) = S ∩ (g ⁻¹' Palette.cell 3 i) := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx,he x hx]
    simp [hx]
  rw [hh] at hi
  exact hi (hs.inter (decidable_preimage (Palette.cell_decidable _ _) hg))

theorem not_computable : ¬ IsComputable (swap U.pair) encBits encBits := by
  intro h
  have hs : IsDecidable (Set.univ : Set Word) encBits := by
    simpa using (isDecidable_of_mem_P (enc := encBits) empty_mem_P).compl
  exact U.no_computable_patch hs Set.infinite_univ (fun _ => Iff.rfl) h (fun _ _ => rfl)

end Universal
end QGCT.Uniform
