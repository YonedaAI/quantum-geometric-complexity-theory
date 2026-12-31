module

public import QGCT.Quantum.ProbeCycles
public import QGCT.Quantum.ProbeReuse

/-!
# Disjoint probes of a common quadratic table

Keep three base cycles on A, B and D. Store the table on arcs from A
to the successors of B. Each pivot p in D has a disjoint set of query
coordinates. Selecting p → σ(i) and j → σ(p) forces i → σ(j) in every
spanning cycle, and these three changes join the base cycles.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm Cslib QGCT.BooleanSemantics

namespace QGCT.Quantum.Pivot.Layout

variable {m : ℕ} {A B D : Finset (Fin m)} (L : Layout A B D)

def owns (p : ↥D) (r q : Fin m) : Prop :=
  r = p.val ∧ L.perm.symm q ∈ A ∨ r ∈ B ∧ q = L.perm p.val

def base (d : ↥A × ↥B → Bool) (r q : Fin m) : Prop :=
  q = L.perm r ∨ ∃ i : ↥A, ∃ j : ↥B, r = i.val ∧ q = L.perm j.val ∧ d (i,j) = true

def request (p : ↥D) (u : ↥A × ↥B) (r q : Fin m) : Prop :=
  r = p.val ∧ q = L.perm u.1.val ∨ r = u.2.val ∧ q = L.perm p.val

open Classical in
def probes (p : ↥D) : IndexProbe (m*m) (↥A × ↥B) where
  block := univ.filter fun k => Function.uncurry (L.owns p) (finProdFinEquiv.symm k)
  table d k := decide (Function.uncurry (L.base d) (finProdFinEquiv.symm k))
  query u k := decide (Function.uncurry (L.request p u) (finProdFinEquiv.symm k))

@[simp] lemma mem_block {p : ↥D} {r q : Fin m} :
    finProdFinEquiv (r,q) ∈ (L.probes p).block ↔ L.owns p r q := by
  classical
  simp only [probes,mem_filter,mem_univ,true_and,Equiv.symm_apply_apply]; rfl

theorem disjoint : IndexProbe.Disjoint L.probes := by
  intro k p u hp hu
  obtain ⟨⟨r,q⟩,rfl⟩ := finProdFinEquiv.surjective k
  rw [mem_block,owns] at hp hu
  apply Subtype.ext
  rcases hp with ⟨hp,_⟩ | ⟨hb,hp⟩ <;> rcases hu with ⟨hu,_⟩ | ⟨hb',hu⟩
  · exact hp.symm.trans hu
  · exact (disjoint_right.mp L.bd p.property (hp ▸ hb')).elim
  · exact (disjoint_right.mp L.bd u.property (hu ▸ hb)).elim
  · exact L.perm.injective (hp.symm.trans hu)

lemma request_owns {p : ↥D} {u : ↥A × ↥B} {r q : Fin m} (h : L.request p u r q) :
    L.owns p r q := by
  rcases h with ⟨hp,rfl⟩ | ⟨rfl,hq⟩
  · exact Or.inl ⟨hp,by simp⟩
  · exact Or.inr ⟨u.2.property,hq⟩

lemma base_free {p : ↥D} {d : ↥A × ↥B → Bool} {r q : Fin m} (h : L.base d r q) :
    ¬L.owns p r q := by
  intro hp
  rcases h with hq | ⟨i,j,rfl,hq,_⟩
  · subst q
    rcases hp with ⟨rfl,ha⟩ | ⟨hb,he⟩
    · exact disjoint_right.mp L.ad p.property (by simpa using ha)
    · exact disjoint_right.mp L.bd p.property ((L.perm.injective he) ▸ hb)
  · rcases hp with ⟨he,_⟩ | ⟨hb,_⟩
    · exact disjoint_right.mp L.ad p.property (he ▸ i.property)
    · exact disjoint_left.mp L.ab i.property hb

lemma test_iff (p : ↥D) (d : ↥A × ↥B → Bool) (u : ↥A × ↥B) (r q : Fin m) :
    (L.probes p).input d u (finProdFinEquiv (r,q)) = true ↔
      L.base d r q ∨ L.request p u r q := by
  classical
  rw [IndexProbe.input,mix]
  by_cases h : finProdFinEquiv (r,q) ∈ (L.probes p).block
  · rw [ite_eq_left h]
    have hn : ¬L.base d r q := fun ha => L.base_free ha (L.mem_block.mp h)
    simp only [probes,Equiv.symm_apply_apply,decide_eq_true_eq,hn,false_or]; rfl
  · rw [ite_eq_right h]
    have hn : ¬L.request p u r q := fun ha => h (L.mem_block.mpr (L.request_owns ha))
    simp only [probes,Equiv.symm_apply_apply,decide_eq_true_eq,hn,or_false]; rfl

/-- A tour must leave D, so the requested outgoing arc of p is compulsory. -/
private lemma forced {p : ↥D} {d : ↥A × ↥B → Bool} {i : ↥A} {j : ↥B}
    {ρ : Perm (Fin m)} (hc : ρ.IsCycleOn Set.univ)
    (h : ∀ r, L.base d r (ρ r) ∨ L.request p (i,j) r (ρ r)) :
    ρ p.val = L.perm i.val := by
  by_contra he
  have hm : Set.MapsTo ρ (D : Set (Fin m)) (D : Set (Fin m)) := by
    intro r hr
    rcases h r with (hq | ⟨a,b,ha,_,_⟩) | (⟨hp,hq⟩ | ⟨hj,_⟩)
    · rw [hq]
      exact L.third.1.mapsTo hr
    · exact (disjoint_left.mp L.ad a.property (ha ▸ hr)).elim
    · exact (he (hp ▸ hq)).elim
    · exact (disjoint_left.mp L.bd j.property (hj ▸ hr)).elim
  exact leaves hm p.property (disjoint_left.mp L.ad i.property)
    (hc.2 (Set.mem_univ _) (Set.mem_univ _))

theorem reads (p : ↥D) : (L.probes p).Reads (directedHamiltonian m) := by
  rintro d ⟨i,j⟩
  apply Bool.eq_iff_iff.mpr
  rw [directedHamiltonian_iff]
  have hip : i.val ≠ p.val := fun he => disjoint_right.mp L.ad p.property (he ▸ i.property)
  have hij : i.val ≠ j.val := fun he => disjoint_right.mp L.ab j.property (he ▸ i.property)
  have hjp : j.val ≠ p.val := fun he => disjoint_right.mp L.bd p.property (he ▸ j.property)
  constructor
  · rintro ⟨ρ,hρ,hs⟩
    have h r := (L.test_iff p d (i,j) r (ρ r)).mp (hs r)
    have hp := L.forced hρ h
    rcases h i.val with (hq | ⟨a,b,ha,hq,hd⟩) | (⟨he,_⟩ | ⟨he,_⟩)
    · exact (hip (ρ.injective (hq.trans hp.symm))).elim
    · have hi : i = a := Subtype.ext ha
      subst a
      have hb : b = j := by
        rcases h b.val with (hb | ⟨a,_,ha,_,_⟩) | (⟨he,_⟩ | ⟨he,_⟩)
        · exact (disjoint_right.mp L.ab b.property ((ρ.injective (hq.trans hb.symm)) ▸
            i.property)).elim
        · exact (disjoint_right.mp L.ab b.property (ha.symm ▸ a.property)).elim
        · exact (disjoint_right.mp L.bd p.property (he ▸ b.property)).elim
        · exact Subtype.ext he
      exact hb ▸ hd
    · exact (hip he).elim
    · exact (hij he).elim
  · intro hd
    refine ⟨_,L.joins i j p,fun r => (L.test_iff p d (i,j) r _).mpr ?_⟩
    rw [Perm.mul_apply,Perm.mul_apply]
    by_cases hi : r = i.val
    · rw [hi,swap_apply_of_ne_of_ne hij hip,swap_apply_left]
      exact Or.inl (Or.inr ⟨i,j,rfl,rfl,hd⟩)
    by_cases hj : r = j.val
    · rw [hj,swap_apply_left,swap_apply_of_ne_of_ne hip.symm hjp.symm]
      exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    by_cases hp : r = p.val
    · rw [hp,swap_apply_right,swap_apply_right]
      exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    rw [swap_apply_of_ne_of_ne hj hp,swap_apply_of_ne_of_ne hi hj]
    exact Or.inl (Or.inl rfl)

end QGCT.Quantum.Pivot.Layout
