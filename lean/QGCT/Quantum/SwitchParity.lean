module

public import QGCT.Quantum.SwitchCore

/-!
# Excluding two unintended routes

The two witnesses may share their switching area with two additional
fixed arcs. If the second witness's selected edge is absent, the two
other possible permutations differ from the first witness by a swap
or a four-cycle. Both have the wrong sign for a spanning cycle.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Switch.Frame

variable {m : ℕ} (F : Frame m) {σ Q ρ : Perm (Fin m)}

def Allowed (p q : Fin m) : Prop :=
  q = p ∨ q = F.turn p ∨ (p = F.g ∧ q = F.a) ∨ (p = F.a ∧ q = F.r)

lemma Allowed.fixed {F : Frame m} {p q : Fin m} (h : F.Allowed p q) (hp : p ∉ F.cuts) :
    q = p := by
  rcases h with h | h | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact h
  · exact h.trans (F.turn_fixed hp)
  · exact (hp (by simp)).elim
  · exact (hp (by simp)).elim

include F in
private lemma sign_cycle (hQ : Q.IsCycleOn Set.univ) :
    sign Q = -(-1) ^ m := by
  have h : (Set.univ : Set (Fin m)).Nontrivial := ⟨F.g, Set.mem_univ _, F.r, Set.mem_univ _, F.gr⟩
  have hc : Q.IsCycle := ⟨F.g, hQ.apply_ne h (Set.mem_univ _),
    fun _ _ => hQ.2 (Set.mem_univ _) (Set.mem_univ _)⟩
  have hs : Q.supportFinset = univ := by
    ext p
    simp [mem_supportFinset_iff, hQ.apply_ne h (Set.mem_univ p)]
  rw [hc.sign, hs, card_univ, Fintype.card_fin]

include F in
lemma even_change (hQ : Q.IsCycleOn Set.univ) (hρ : ρ.IsCycleOn Set.univ) :
    sign (Q⁻¹ * ρ) = 1 := by
  have he : sign Q = sign ρ := (F.sign_cycle hQ).trans (F.sign_cycle hρ).symm
  rw [map_mul, map_inv, he, inv_mul_cancel]

theorem unique_of_even (ha : ∀ p, F.Allowed p (σ p)) (hs : sign σ = 1)
    (hne : σ F.g ≠ F.r) : σ = 1 := by
  have hg : σ F.g = F.g ∨ σ F.g = F.a := by
    simpa [Allowed, F.ga, hne] using ha F.g
  have hr : σ F.r = F.r ∨ σ F.r = F.a := by
    simpa [Allowed, F.gr.symm, F.ra] using ha F.r
  have ha' : σ F.a = F.a ∨ σ F.a = F.b ∨ σ F.a = F.r := by
    simpa [Allowed, F.ga.symm] using ha F.a
  have hb : σ F.b = F.b ∨ σ F.b = F.c := by
    simpa [Allowed, F.gb.symm, F.ab.symm] using ha F.b
  have hc : σ F.c = F.c ∨ σ F.c = F.g := by
    simpa [Allowed, F.gc.symm, F.ac.symm] using ha F.c
  rcases hg with hg | hg
  · have hc' := hc.resolve_right (fun h => F.gc (σ.injective (hg.trans h.symm)))
    have hb' := hb.resolve_right (fun h => F.bc (σ.injective (h.trans hc'.symm)))
    have han : σ F.a ≠ F.b := fun h => F.ab (σ.injective (h.trans hb'.symm))
    rcases hr with hr | hr
    · have ha'' := ha'.resolve_right (fun h => h.elim han
        (fun h => F.ra (σ.injective (hr.trans h.symm))))
      ext p : 1
      by_cases hp : p ∈ F.cuts
      · rcases F.mem_cuts.mp hp with rfl | rfl | rfl | rfl | rfl <;> rw [one_apply] <;> assumption
      exact (ha p).fixed hp
    have ha'' := (ha'.resolve_left
      (fun h => F.ra (σ.injective (hr.trans h.symm)))).resolve_left han
    have he : σ = swap F.r F.a := by
      ext p : 1
      by_cases hp : p ∈ F.cuts
      · rcases F.mem_cuts.mp hp with rfl | rfl | rfl | rfl | rfl
        · rw [hg, swap_apply_of_ne_of_ne F.gr F.ga]
        · rw [hr, swap_apply_left]
        · rw [ha'', swap_apply_right]
        · rw [hb', swap_apply_of_ne_of_ne F.rb.symm F.ab.symm]
        · rw [hc', swap_apply_of_ne_of_ne F.rc.symm F.ac.symm]
      rw [(ha p).fixed hp, swap_apply_of_ne_of_ne
        (show p ≠ F.r by rintro rfl; exact hp (by simp))
        (show p ≠ F.a by rintro rfl; exact hp (by simp))]
    rw [he, sign_swap F.ra] at hs
    exact absurd hs (by decide)
  · have hr' := hr.resolve_right (fun h => F.gr (σ.injective (hg.trans h.symm)))
    have ha'' := (ha'.resolve_left (fun h => F.ga (σ.injective (hg.trans h.symm)))).resolve_right
      (fun h => F.ra (σ.injective (hr'.trans h.symm)))
    have hb' := hb.resolve_left (fun h => F.ab (σ.injective (ha''.trans h.symm)))
    have hc' := hc.resolve_left (fun h => F.bc (σ.injective (hb'.trans h.symm)))
    have he : σ = swap F.g F.c * swap F.g F.b * swap F.g F.a := by
      ext p : 1
      rw [Perm.mul_apply, Perm.mul_apply]
      by_cases hp : p ∈ F.cuts
      · rcases F.mem_cuts.mp hp with rfl | rfl | rfl | rfl | rfl
        · rw [hg, swap_apply_left, swap_apply_of_ne_of_ne F.ga.symm F.ab,
            swap_apply_of_ne_of_ne F.ga.symm F.ac]
        · rw [hr', swap_apply_of_ne_of_ne F.gr.symm F.ra,
            swap_apply_of_ne_of_ne F.gr.symm F.rb, swap_apply_of_ne_of_ne F.gr.symm F.rc]
        · rw [ha'', swap_apply_right, swap_apply_left, swap_apply_of_ne_of_ne F.gb.symm F.bc]
        · rw [hb', swap_apply_of_ne_of_ne F.gb.symm F.ab.symm, swap_apply_right, swap_apply_left]
        · rw [hc', swap_apply_of_ne_of_ne F.gc.symm F.ac.symm,
            swap_apply_of_ne_of_ne F.gc.symm F.bc.symm, swap_apply_right]
      rw [(ha p).fixed hp]
      simp only [mem_cuts, not_or] at hp
      simp [swap_apply_def, hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]
    rw [he, map_mul, map_mul, sign_swap F.gc, sign_swap F.gb, sign_swap F.ga] at hs
    exact absurd hs (by decide)

theorem unique_cycle (hQ : Q.IsCycleOn Set.univ) (hρ : ρ.IsCycleOn Set.univ)
    (ha : ∀ p, F.Allowed p (Q.symm (ρ p))) (hne : ρ F.g ≠ Q F.r) : ρ = Q := by
  have h := F.unique_of_even (σ := Q⁻¹ * ρ) ha (F.even_change hQ hρ)
    (fun h => hne (Q.symm_apply_eq.mp h))
  exact (inv_mul_eq_one.mp h).symm

end QGCT.Quantum.Switch.Frame
