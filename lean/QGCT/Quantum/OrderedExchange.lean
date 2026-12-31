module

public import QGCT.Quantum.DescendingCycle

/-!
# Why a full cycle cannot use the forward chords

The reserve has exactly as many vertices as the exceptional set. Thus
ordinary vertices run in one uninterrupted descending block. If a
competing cycle changes at least two ordinary rows, the two smallest
changed rows trap a proper interval in a cycle. If it changes exactly
one, the permutation differs by a transposition.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm QGCT.BooleanSemantics

namespace QGCT.Quantum.Triangle

variable {m : ℕ} {B X : Finset (Fin m)} {π ρ : Perm (Fin m)} {i j : Fin m}

/-- No interruption of the descending run above its smallest member. -/
lemma contiguous (hi : i ∈ X) (hc : X.card = B.card) (hd : Disjoint X B)
    (hπ : ∀ p, p ≠ i → Good B (X ∪ B)ᶜ p (π p))
    {p r : Fin m} (hp : p ∈ (X ∪ B)ᶜ) (hr : r ∈ (X ∪ B)ᶜ) (hlt : p < r) :
    π r ∈ (X ∪ B)ᶜ ∧ p ≤ π r ∧ π r < r := by
  let V := (X ∪ B)ᶜ
  have sep (x) (hx : x ∈ V) : x ∉ X ∧ x ∉ B := notMem_union.mp (mem_compl.mp hx)
  have step (x) (hx : x ∈ V) : π x ∈ B ∨
      (x ∈ V ∧ π x ∈ V ∧ π x < x ∧ ∀ v ∈ V, v < x → v ≤ π x) :=
    (hπ x (ne_of_mem_of_not_mem hi (sep _ hx).1).symm).resolve_left (sep _ hx).2
  rcases step r hr with h | ⟨_,hr',hrl,ha⟩
  swap
  · exact ⟨hr',ha _ hp hlt,hrl⟩
  let a := V.min' ⟨p,hp⟩
  have ha : a ∈ V := min'_mem _ _
  have har : a < r := lt_of_le_of_lt (min'_le _ _ hp) hlt
  have hB : π a ∈ B := (step _ ha).resolve_right
    (fun hu => hu.2.2.1.not_ge (min'_le _ _ hu.2.1))
  have hsub : (insert r (insert a (X.erase i))).image π ⊆ B := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    rcases mem_insert.mp hx with rfl | hx
    · exact h
    rcases mem_insert.mp hx with rfl | hx
    · exact hB
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    rcases hπ x hne with h | h | ⟨h,_⟩
    · exact (disjoint_left.mp hd hx h).elim
    · exact h
    · exact ((sep _ h).1 hx).elim
  have hc' := card_le_card hsub
  rw [card_image_of_injective _ π.injective,card_insert_of_notMem
      (by simp [har.ne.symm,(sep r hr).1]),card_insert_of_notMem
      (by simp [(sep a ha).1]),card_erase_of_mem hi] at hc'
  omega

private lemma cycle_sign (hij : i ≠ j) (h : π.IsCycleOn Set.univ) :
    sign π = -(-1)^m := by
  have hn : (Set.univ : Set (Fin m)).Nontrivial := ⟨i,Set.mem_univ _,j,Set.mem_univ _,hij⟩
  have hc : π.IsCycle := ⟨i,h.apply_ne hn (Set.mem_univ _),
    fun _ _ => h.2 (Set.mem_univ _) (Set.mem_univ _)⟩
  have hs : π.supportFinset = univ := by
    ext p
    simp [mem_supportFinset_iff,h.apply_ne hn (Set.mem_univ p)]
  rw [hc.sign,hs,card_univ,Fintype.card_fin]

private lemma another (hπ : π.IsCycleOn Set.univ) (hρ : ρ.IsCycleOn Set.univ)
    {p : Fin m} (hpi : p ≠ i) (hp : ρ i = π p) :
    ∃ r, r ≠ i ∧ r ≠ p ∧ π r ≠ ρ r := by
  by_contra! hn
  have he : ρ = π * swap i p := by
    obtain ⟨q,hq⟩ := ρ.surjective (π i)
    have hqi : q ≠ i := by
      intro h
      subst q
      exact hpi (π.injective (hp.symm.trans hq))
    have hqp : q = p := by
      by_contra h
      exact hqi (π.injective ((hn _ hqi h).trans hq))
    subst q
    ext x
    by_cases hi : x = i
    · rw [hi,Perm.mul_apply,swap_apply_left,hp]
    by_cases h : x = p
    · rw [h,Perm.mul_apply,swap_apply_right,hq]
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne hi h,hn _ hi h]
  have hs : sign (π⁻¹ * ρ) = 1 := by
    rw [map_mul,map_inv,cycle_sign hpi hπ,← cycle_sign hpi hρ,inv_mul_cancel]
  rw [he,inv_mul_cancel_left,sign_swap hpi.symm] at hs
  exact (by decide : (-1 : ℤˣ) ≠ 1) hs

/-- The competing object must itself be a single cycle. The forward
chords may otherwise create smaller disjoint cycles. -/
theorem ordered_no_exchange (hi : i ∈ X) (hc : X.card = B.card) (hd : Disjoint X B)
    (hπ : π.IsCycleOn Set.univ) (hρ : ρ.IsCycleOn Set.univ)
    (hg : ∀ p, p ≠ i → Good B (X ∪ B)ᶜ p (π p))
    (hne : π i ≠ ρ i)
    (hm : ∀ p, π p ≠ ρ p →
      p ∉ B ∧ ρ p ∉ B ∧ (p ∈ X ∨ p < ρ p)) : False := by
  let V := (X ∪ B)ᶜ
  let D := univ.filter fun p => p ≠ i ∧ π p ≠ ρ p
  have desc (p) (hp : p ∈ D) : p ∈ V ∧ π p ∈ V ∧ π p < p ∧ p < ρ p := by
    obtain ⟨hpi,hp⟩ := (mem_filter.mp hp).2
    obtain ⟨hB,_,hup⟩ := hm p hp
    obtain ⟨q,hq⟩ := ρ.surjective (π p)
    have he : π q ≠ ρ q := by
      intro h
      have : q = p := π.injective (h.trans hq)
      exact hp (this ▸ h)
    have hb : π p ∉ B := hq ▸ (hm q he).2.1
    rcases hg p hpi with h | h | ⟨hv,hv',hlt,_⟩
    · exact (hB h).elim
    · exact (hb h).elim
    · exact ⟨hv,hv',hlt,hup.resolve_left (fun h => mem_compl.mp hv (mem_union_left _ h))⟩
  have prev (p) (hp : p ∈ D) :
      ρ i = π p ∨ ∃ q ∈ D, q < π p ∧ ρ q = π p := by
    obtain ⟨q,hq⟩ := ρ.surjective (π p)
    by_cases hqi : q = i
    · exact Or.inl (hqi ▸ hq)
    have hdq : q ∈ D := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,hqi,fun h => ?_⟩
      have : q = p := π.injective (h.trans hq)
      exact (mem_filter.mp hp).2.2 (this ▸ h)
    exact Or.inr ⟨q,hdq,(desc _ hdq).2.2.2.trans_eq hq,hq⟩
  have hn : D.Nonempty := by
    obtain ⟨p,hp⟩ := π.surjective (ρ i)
    have hpi : p ≠ i := fun h => hne (h ▸ hp)
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,hpi,fun h => hpi (ρ.injective (h.symm.trans hp))⟩⟩
  let p := D.min' hn
  have hp : p ∈ D := min'_mem _ _
  have hpi := (mem_filter.mp hp).2.1
  have hip : ρ i = π p := by
    rcases prev p hp with h | ⟨q,hq,hlt,_⟩
    · exact h
    · exact ((hlt.trans (desc _ hp).2.2.1).not_ge (min'_le _ _ hq)).elim
  have hn' : (D.erase p).Nonempty := by
    obtain ⟨r,hri,hrp,he⟩ := another hπ hρ hpi hip
    exact ⟨r,mem_erase.mpr ⟨hrp,mem_filter.mpr ⟨mem_univ _,hri,he⟩⟩⟩
  let r := (D.erase p).min' hn'
  obtain ⟨hrp,hr⟩ : r ≠ p ∧ r ∈ D := mem_erase.mp (min'_mem _ _)
  obtain ⟨_,hvr,hlt,_⟩ := desc r hr
  have hpr : p < π r ∧ ρ p = π r := by
    rcases prev r hr with h | ⟨q,hq,hqr,h⟩
    · exact (hrp (π.injective (h.symm.trans hip))).elim
    have hqp : q = p := by
      by_contra hne
      have hqe : q ∈ D.erase p := mem_erase.mpr ⟨hne,hq⟩
      exact (hqr.trans hlt).not_ge (min'_le _ _ hqe)
    exact hqp ▸ And.intro hqr h
  let I : Set (Fin m) := {x | x ∈ V ∧ p ≤ x ∧ x ≤ π r}
  have hI : Set.MapsTo ρ I I := by
    rintro x ⟨hx,hpx,hxr⟩
    rcases hpx.eq_or_lt with h | h
    · subst x
      rw [hpr.2]
      exact ⟨hvr,hpr.1.le,le_rfl⟩
    have he : π x = ρ x := by
      by_contra hne
      have hxi : x ≠ i := fun h => mem_compl.mp hx (mem_union_left _ (h.symm ▸ hi))
      have he : x ∈ D.erase p :=
        mem_erase.mpr ⟨h.ne.symm,mem_filter.mpr ⟨mem_univ _,hxi,hne⟩⟩
      exact (hxr.trans_lt hlt).not_ge (min'_le _ _ he)
    obtain ⟨h₁,h₂,h₃⟩ := contiguous hi hc hd hg (desc _ hp).1 hx h
    rw [← he]
    exact ⟨h₁,h₂,h₃.le.trans hxr⟩
  have hpI : p ∈ I := ⟨(desc _ hp).1,le_rfl,hpr.1.le⟩
  obtain ⟨n,he⟩ := (hρ.2 (Set.mem_univ p) (Set.mem_univ i)).exists_nat_pow_eq
  have hiI : i ∈ I := he ▸ (hI.perm_pow n) hpI
  exact mem_compl.mp hiI.1 (mem_union_left _ hi)

end QGCT.Quantum.Triangle
