module

public import QGCT.Quantum.SwitchPlacement

/-!
# A third variable touching its own prescribed bits

The three-row gadget remains valid when additional pins meet an
endpoint of its third variable. A pin may not connect the first two
variables to the third. In a supported permutation all pinned edges
must connect exposed positions. The only possible ones are the two
crossed endpoints of the first pair.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib QGCT.BooleanSemantics

namespace QGCT.Quantum.Switch

variable {m : ℕ} {X : Finset (Fin m)} {u v g d b e : Fin m}
    {F : Frame m} {Q ρ : Perm (Fin m)} {R : Finset (Fin (m*m))}

abbrev edge (u v : Fin m) : Fin (m*m) := finProdFinEquiv (u,v)

/-- Pins avoid the three requested coordinates and do not cross between
the two groups of endpoints. -/
structure Safe (R : Finset (Fin (m*m))) (u v g d b e : Fin m) : Prop where
  first : edge u v ∉ R
  second : edge g d ∉ R
  third : edge b e ∉ R
  away : ∀ p q, edge p q ∈ R → (p = u ∨ p = g) → q ≠ e
  back : ∀ p q, edge p q ∈ R → p = b → q ≠ v ∧ q ≠ d

namespace Placed

theorem pinned (h : Placed F X u v F.g d F.b e)
    (ho : ∀ p ∈ insert e (X ∪ F.cuts), p ∉ ({u,F.r,F.b} : Finset (Fin m)) →
      Q p ∉ insert e (X ∪ F.cuts))
    (hx : Q u = v) (hy : Q F.r = d) (hz : Q F.b = e)
    (hR : Safe R u v F.g d F.b e)
    (hr : ∀ p q, edge p q ∈ R → p ∈ insert e (insert F.b X) ∧ q ∈ insert e (insert F.b X))
    (ha : ∀ p, ρ p = Q p ∨ ρ p = Q (F.turn p) ∨ edge p (ρ p) ∈ R)
    (p) (hp : edge p (ρ p) ∈ R) :
    ((p = u ∧ ρ p = d) ∨ (p = F.g ∧ ρ p = v)) ∧
      ρ p ≠ Q p ∧ ρ p ≠ Q (F.turn p) := by
  have sub : insert e (insert F.b X) ⊆ insert e (X ∪ F.cuts) :=
    insert_subset_insert _ (insert_subset (by simp) subset_union_left)
  have fixed (t : Fin m) (ht : t ∉ F.cuts) : ρ t = Q t := by
    rcases ha t with he | he | hem
    · exact he
    · exact he.trans (congrArg Q (F.turn_fixed ht))
    have hne : t ∉ ({u,F.r,F.b} : Finset (Fin m)) := by
      intro hmem
      rcases h.location with h' | h' | h' <;> simp [h'] at hmem <;> apply ht <;> simp <;> tauto
    have hclean := ho t (sub (hr _ _ hem).1) hne
    obtain ⟨a,ha'⟩ := ρ.surjective (Q t)
    rcases ha a with he | he | hem'
    · exact (Q.injective (he.symm.trans ha')) ▸ ha'
    · have het := F.turn.injective ((Q.injective (he.symm.trans ha')).trans (F.turn_fixed ht).symm)
      exact het ▸ ha'
    exact (hclean (ha' ▸ sub (hr _ _ hem').2)).elim
  let q := Q.symm (ρ p)
  have he : Q q = ρ p := Q.apply_symm_apply _
  have hqc : q ∈ F.cuts := by
    by_contra hq
    have hq' := ρ.injective ((fixed q hq).trans he)
    exact ho q (hq'.symm ▸ sub (hr _ _ hp).1) (by
      intro hmem
      rcases h.location with h' | h' | h' <;> simp [h'] at hmem <;> apply hq <;> simp <;> tauto)
      (he.symm ▸ sub (hr _ _ hp).2)
  have hpc : p ∈ F.cuts := by
    by_contra hpc'
    exact hpc' (Q.injective (he.trans (fixed p hpc')) ▸ hqc)
  have hqs : q ∈ ({u,F.r,F.b} : Finset (Fin m)) := by
    by_contra hn
    exact ho q (mem_insert_of_mem (mem_union_right _ hqc)) hn (he.symm ▸ sub (hr _ _ hp).2)
  have hhead : ρ p = v ∨ ρ p = d ∨ ρ p = e := by
    rw [← he]
    simp only [mem_insert,mem_singleton] at hqs
    rcases hqs with he' | he' | he' <;> simp [he',hx,hy,hz]
  have htail : p = u ∨ p = F.g := by
    rcases mem_insert.mp (hr _ _ hp).1 with hm | hm
    · exact (h.yhead (hm ▸ hpc)).elim
    rcases mem_insert.mp hm with hm | hm
    · have hn := hR.back _ _ hp hm
      have hpe := (hhead.resolve_left hn.1).resolve_left hn.2
      exact (hR.third (by rw [hpe,hm] at hp; exact hp)).elim
    exact h.clean _ hpc hm
  have hc : ρ p = v ∨ ρ p = d := by
    rcases hhead with hs | hs | hs
    · exact Or.inl hs
    · exact Or.inr hs
    exact (hR.away _ _ hp htail hs).elim
  rcases htail with hpu | hpg
  · have hne : ρ p ≠ v := fun heq => hR.first (by rw [heq,hpu] at hp; exact hp)
    have hd := hc.resolve_left hne
    refine ⟨Or.inl ⟨hpu,hd⟩,fun hs => hne (hs.trans ((congrArg Q hpu).trans hx)),?_⟩
    intro hs
    have hp' := F.turn.injective ((Q.injective ((hs.symm.trans hd).trans hy.symm)).trans
      F.turn_g.symm)
    exact hR.second (by rw [hd,hp'] at hp; exact hp)
  have hne : ρ p ≠ d := fun heq => hR.second (by rw [heq,hpg] at hp; exact hp)
  have hv := hc.resolve_right hne
  refine ⟨Or.inr ⟨hpg,hv⟩,?_,fun hs => hne (by rw [hs,hpg,F.turn_g,hy])⟩
  intro hs
  have hp' := Q.injective ((hs.symm.trans hv).trans hx.symm)
  exact hR.first (by rw [hv,hp'] at hp; exact hp)

end Placed

end QGCT.Quantum.Switch
