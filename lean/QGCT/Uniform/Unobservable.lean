module

public import QGCT.Uniform.SectorDiagonal
import CslibFrontier.Computability.Complexity.Classes.EXP.PaddedP
import CslibFrontier.Computability.Complexity.Classes.EXP.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Tactic.PolyTime

/-!
# Recognizing the stationary words is outside EXP

Let Q be any EXP predicate containing the tails of all the marker
sequences. Infinitely many moved pairs lie entirely inside Q. Yet
each individual marker sequence is eventually stationary.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM

namespace QGCT.Uniform.Level

theorem exp_inter {A B : Set Word} (ha : A ∈ EXP encBits) (hb : B ∈ EXP encBits) :
    A ∩ B ∈ EXP encBits := by
  obtain ⟨L,hl,f,hf,he⟩ := exists_mem_P_delimit_append_mem_iff_of_mem_EXP ha
  obtain ⟨M,hm,g,hg,hd⟩ := exists_mem_P_delimit_append_mem_iff_of_mem_EXP hb
  obtain ⟨q,hq,h⟩ := mem_P.mp (inter_mem_P hl hm)
  let s := encProd encBits encUnary
  let ℓ := fun x : Word => f (encBits x).length + g (encBits x).length
  have hu : ComputableInPolyTime (q ∘ s) s encBool := hq.comp (.of_eq fun _ => rfl)
  have ht : ComputableInPolyTime ℓ encBits encUnary := by unfold ℓ; fun_prop
  have hw := setOf_mem_EXP_of_computableInPolyTime_pad hu ht
  convert hw using 1
  ext x
  let y := encUnary (2 ^ ℓ x)
  have hy : y.length = 2 ^ ℓ x := by simp [y]
  change (x ∈ A ∧ x ∈ B) ↔ q (delimit (encBits x) ++ y) = true
  rw [← h,Set.mem_inter_iff,he x y,hd x y]
  · rw [hy]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  rw [hy]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)

def markers (i : ℕ) := {x : Word | x = mark i x.length}

theorem markers_poly (i : ℕ) : markers i ∈ P encBits := by
  refine mem_P.mpr ⟨fun x => decide (x = mark i x.length),?_,fun _ => by simp [markers]⟩
  polytime [mark]

theorem Preserves.fixed {S : Quiet} (he : Preserves S.pair) (i : ℕ) :
    ∀ᶠ n in atTop, swap S.pair (mark i n) = mark i n := by
  have hu := (swap_cofinite_iff S.pair (P := (· ∈ markers i))).mpr
    (S.quiet _ (markers_poly i))
  rw [eventually_cofinite] at hu
  obtain ⟨t,ht⟩ := (hu.image List.length).bddAbove
  filter_upwards [eventually_gt_atTop t,eventually_ge_atTop i] with n hn hi
  have hh : mark i n ∈ markers i ↔ swap S.pair (mark i n) ∈ markers i := by
    by_contra h
    exact hn.not_ge (ht ⟨mark i n,fun heq => h heq.symm,mark_length hi⟩)
  have hw := hh.mp (show mark i n ∈ markers i by simp [markers,mark_length hi])
  simpa only [markers,Set.mem_ofPred_eq,he.invariant,mark_length hi] using hw

def ContainsTails (Q : Set Word) := ∀ i, ∀ᶠ n in atTop, mark i n ∈ Q

theorem no_separator {Q : Set Word} (h : ContainsTails Q) :
    ¬Separates (Q ∩ diagonal) (Q ∩ diagonalᶜ) := by
  rintro ⟨S,hs,hp,hh⟩
  have he (L) (hl : L ∈ S) :
      ∀ᶠ n in atTop, ∃ x ∈ Q, x.length = n ∧ ¬ (x ∈ diagonal ↔ x ∈ L) := by
    obtain ⟨i,hi⟩ := defeats_on_mark (hp hl)
    filter_upwards [hi,h i,eventually_ge_atTop i] with n hn hx hle
    exact ⟨mark i n,hx,mark_length hle,hn⟩
  obtain ⟨n,hn⟩ := ((eventually_all_finite hs).mpr he).exists
  obtain ⟨L,hl,hd⟩ := hh n
  obtain ⟨x,hx,hxl,he'⟩ := hn L hl
  exact he' ⟨fun h => (hd x hxl).1 ⟨hx,h⟩,fun h => Classical.byContradiction
    (fun h' => (hd x hxl).2 ⟨hx,h'⟩ h)⟩

namespace Detector

variable (U : Detector)

theorem moved_inside {Q : Set Word} (hq : Q ∈ EXP encBits) (h : ContainsTails Q) :
    ∃ᶠ n in atTop, U.pair (n,false) ∈ Q ∧ U.pair (n,true) ∈ Q := by
  have ha := E_subset_EXP diagonal_E
  exact (U.loud _ (exp_inter hq ha) _ (exp_inter hq (compl_mem_EXP ha))
    (disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right)
    (no_separator h)).mono fun _ hn => ⟨hn.1.1,hn.2.1⟩

theorem fixed_outside : {x | swap U.pair x = x} ∉ EXP encBits := by
  intro hp
  obtain ⟨n,hx,_⟩ := (U.moved_inside hp U.preserves.fixed).exists
  change swap U.pair (U.pair (n,false)) = U.pair (n,false) at hx
  rw [swap_apply] at hx
  exact (by decide : true ≠ false) (Prod.mk.inj (U.pair.injective hx)).2

theorem support_outside : {x | swap U.pair x ≠ x} ∉ EXP encBits := by
  intro hp
  exact U.fixed_outside (by simpa [Set.compl_ofPred] using compl_mem_EXP hp)

end Detector
end QGCT.Uniform.Level
