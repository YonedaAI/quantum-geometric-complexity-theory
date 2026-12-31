module

public import QGCT.Quantum.ResidualAdvance

/-!
# Bypassing positive literals without introducing any free inversion
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

variable {W : Type*} {F : Form W} {u : W → Atom W}

lemma Light.subst (h : Light F) (hu : ∀ w, Light (.pass (u w))) :
    Light (F.subst u) := by
  cases h with
  | fixed => exact .fixed _
  | relay w =>
    have ht := hu w
    cases e : u w with
    | fixed => rw [Form.subst,Atom.subst,e];exact .fixed _
    | lit p b =>
      rw [e] at ht
      cases ht
      rw [Form.subst,Atom.subst,e]
      exact .relay _

private lemma light_cases {a : Atom W} (h : Light (.pass a)) :
    (∃ b, a = .fixed b) ∨ ∃ w, a = .lit w true := by
  cases h
  · exact Or.inl ⟨_,rfl⟩
  exact Or.inr ⟨_,rfl⟩

lemma Ordinary.subst (h : Ordinary F) (hu : ∀ w, Light (.pass (u w))) :
    Ordinary (F.subst u) := by
  cases h with
  | pass => exact .pass _
  | pair b p w =>
    rcases light_cases (hu p) with ⟨c,h₁⟩ | ⟨v,h₁⟩ <;>
      rcases light_cases (hu w) with ⟨d,h₂⟩ | ⟨r,h₂⟩ <;>
      rw [merge,Form.subst,h₁,h₂]
    · cases b <;> cases c <;> cases d <;> exact .pass _
    · cases b <;> cases c <;> exact .pass _
    · cases b <;> cases d <;> exact .pass _
    cases b
    · exact .pair false _ _
    exact .pair true _ _

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

lemma skip_light (h : Y ⊆ D.waste) (w : Wire n C.size) :
    Light (.pass (D.skip Y w)) := by
  cases w with
  | input => exact .relay _
  | gate q =>
    rw [skip]
    split
    · rename_i hq
      rw [← D.relay_form (D.waste_thin (h hq))]
      exact waste_light (h hq)
    exact .relay _

lemma bypass_aligned (h : D.Separate Y) (ha : D.aligned) :
    (D.passThrough h).apply.aligned := by
  intro g
  refine union_subset (ha g) ?_
  intro i hi
  obtain ⟨w,_,hw⟩ := mem_biUnion.mp hi
  cases w with
  | input => exact (notMem_empty _ hw).elim
  | gate q => exact ha q hw

theorem purge_exact (ho : D.standard) (ha : D.aligned) (hk : D.bounded K) (hp : D.Bound P) :
    ∃ F, D.Advances F K P ∧ F.active = D.active ∧ D.waste.card + 3*F.live.card ≤ 3*D.live.card+1 := by
  obtain ⟨Y,hY,hs,hc⟩ := D.thin_pack (D.waste.erase D.out)
    ((erase_subset _ _).trans D.waste_thin)
  have he := D.bypass_live hs (fun h => (mem_erase.mp (hY h)).1 rfl)
  have hw : D.waste.card ≤ 3*Y.card+1 := by
    by_cases h : D.out ∈ D.waste
    · rw [card_erase_of_mem h] at hc
      omega
    rw [erase_eq_of_notMem h] at hc
    omega
  let F := (D.passThrough hs).apply
  have hu := skip_light (hY.trans (erase_subset _ _))
  have hm : F.mass ⊆ D.mass := by
    intro g hg
    obtain ⟨hl,h⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨(mem_sdiff.mp hl).1,fun t => h (t.subst hu)⟩
  have hb : P+K*P ≤ growth K P := by
    unfold growth
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))
  refine ⟨F,⟨fun g => (ho g).subst hu,bypass_aligned hs ha,
    fun g => (Update.bounded _ hk g).trans (by omega),
    fun g => (D.bypass_bound hs hk hp g).trans hb,sdiff_subset,le_rfl,?_⟩,rfl,?_⟩
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_card hm)) _
  change F.live.card + Y.card = D.live.card at he
  omega

theorem purge (ho : D.standard) (ha : D.aligned) (hk : D.bounded K) (hp : D.Bound P) :
    ∃ F, D.Advances F K P ∧ D.waste.card + 3*F.live.card ≤ 3*D.live.card+1 := by
  obtain ⟨F,h,_,he⟩ := purge_exact ho ha hk hp
  exact ⟨F,h,he⟩

end Frame

end QGCT.Quantum.Residual
