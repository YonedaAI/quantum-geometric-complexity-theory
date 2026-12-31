module

public import QGCT.Masking.TriplePlanes

/-!
# Target-dependent and universal pair queries at weight three

Two target-dependent queries are necessary and sufficient from three
bits onward. To test every target with the same query set, one must
instead distinguish the intersections of all punctured binary planes
with the chosen displacements.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Triples

variable {n : ℕ} {f g : BooleanFunction n} {Q S T : Finset (BitString n)}

def Identifies (f : BooleanFunction n) (Q : Finset (BitString n)) : Prop :=
  ∀ g : BooleanFunction n, Phase.count g = 3 →
    (∀ v ∈ Q, pairMeasurement f v = pairMeasurement g v) → IsTranslate f g

def Universal (Q : Finset (BitString n)) : Prop :=
  ∀ f : BooleanFunction n, Phase.count f = 3 → Identifies f Q

def SeparatesPlanes (Q : Finset (BitString n)) : Prop :=
  ∀ S T : Finset (BitString n), IsPlane S → IsPlane T →
    (∀ v ∈ Q, (v ∈ S ↔ v ∈ T)) → S = T

theorem universal_iff_planes : Universal Q ↔ SeparatesPlanes Q := by
  constructor
  · intro hu S T hs ht he
    obtain ⟨f,hf,rfl⟩ := hs.realized
    obtain ⟨g,hg,rfl⟩ := ht.realized
    exact (translation_iff hf hg).mp
      (hu f hf g hg fun v hv => (pair_eq hf hg v).mpr (he v hv))
  intro hu f hf g hg he
  exact (translation_iff hf hg).mpr
    (hu _ _ (differences_plane hf) (differences_plane hg)
      fun v hv => (pair_eq hf hg v).mp (he v hv))

theorem plane_one_query_fails (hn : 3 ≤ n) (hs : IsPlane S) (v : BitString n) :
    ∃ T, IsPlane T ∧ S ≠ T ∧ (v ∈ S ↔ v ∈ T) := by
  obtain ⟨a,ha,hv⟩ : ∃ a ∈ S, v ∈ S → a = v := by
    by_cases hv : v ∈ S
    · exact ⟨v,hv,fun _ => rfl⟩
    obtain ⟨a,ha⟩ := card_pos.mp (by rw [hs.card]; decide)
    exact ⟨a,ha,fun h => (hv h).elim⟩
  let B := insert (origin n) (insert v (insert (shift a v) S))
  have hb : B.card ≤ 6 := by
    have h₁ := card_insert_le (shift a v) S
    have h₂ := card_insert_le v (insert (shift a v) S)
    have h₃ := card_insert_le (origin n) (insert v (insert (shift a v) S))
    have hh := hs.card
    unfold B
    omega
  have hl : B.card < (univ : Finset (BitString n)).card := by
    simp only [card_univ,BitString,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    exact lt_of_lt_of_le (show B.card < 2^3 by omega) (Nat.pow_le_pow_right (by decide) hn)
  obtain ⟨r,_,hr⟩ := exists_mem_notMem_of_card_lt_card hl
  simp only [B,mem_insert,not_or] at hr
  obtain ⟨hr₁,hr₂,hr₃,hr₄⟩ := hr
  have har : a ≠ r := fun h => hr₄ (h ▸ ha)
  refine ⟨plane a r,plane_valid (hs.nonzero ha) hr₁ har,?_,?_⟩
  · intro he
    exact hr₄ (by rw [he]; simp)
  constructor
  · intro h
    exact (mem_plane _ _ _).mpr (Or.inl (hv h).symm)
  intro h
  rcases (mem_plane _ _ _).mp h with h|h|h
  · exact h.symm ▸ ha
  · exact (hr₂ h.symm).elim
  exact (hr₃ (by rw [h,shift_twice])).elim

theorem one_query_fails (hn : 3 ≤ n) (hf : Phase.count f = 3) (v : BitString n) :
    ∃ g : BooleanFunction n, Phase.count g = 3 ∧ ¬ IsTranslate f g ∧
      pairMeasurement f v = pairMeasurement g v := by
  obtain ⟨T,ht,hne,he⟩ := plane_one_query_fails hn (differences_plane hf) v
  obtain ⟨g,hg,rfl⟩ := ht.realized
  exact ⟨g,hg,mt (translation_iff hf hg).mp hne,(pair_eq hf hg v).mpr he⟩

theorem least_queries (hn : 3 ≤ n) (hf : Phase.count f = 3) :
    IsLeast {d | ∃ Q : Finset (BitString n), Q.card = d ∧ Identifies f Q} 2 := by
  constructor
  · obtain ⟨a,b,_,_,hab,he⟩ := two_queries hf
    refine ⟨{a,b},card_eq_two.mpr ⟨_,_,hab,rfl⟩,?_⟩
    intro g hg h
    apply (he g hg).mpr
    rw [h a (by simp),h b (by simp)]
    constructor <;> linarith
  rintro d ⟨Q,rfl,h⟩
  by_contra! hl
  obtain ⟨v,hv⟩ : ∃ v, ∀ w ∈ Q, w = v := by
    by_cases hz : Q.card = 0
    · exact ⟨origin n,by simp [card_eq_zero.mp hz]⟩
    obtain ⟨v,hv⟩ := card_eq_one.mp (show Q.card = 1 by omega)
    exact ⟨v,by simp [hv]⟩
  obtain ⟨g,hg,hn,he⟩ := one_query_fails hn hf v
  exact hn (h g hg fun w hw => by rw [hv w hw,he])

end Triples

end QGCT.Masking
