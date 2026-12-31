module

public import QGCT.Quantum.DescendingCycle
public import QGCT.Quantum.GateElimination

/-!
# Projection onto a selected arc despite earlier assignments

The earlier entries are forward arcs, processed by decreasing head
label. Additional fixed entries have both endpoints in X. The witness
cycle uses a clean reserve B disjoint from both kinds of entries.
Any competing permutation would have to increase a head label but
could never decrease one. This is impossible for a permutation.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib
open Cslib.ForMathlib.Equiv.Perm (matrixBits matrixBits_finProdFinEquiv)
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Triangle

variable {m : ℕ} {i j : Fin m} {B X : Finset (Fin m)} {π : Perm (Fin m)}
  {T R : Finset (Fin (m * m))}

/-- Previously assigned entries or arbitrary extra fixes among X. -/
def Allowed (B X : Finset (Fin m)) (i j p q : Fin m) : Prop :=
  (p ∉ B ∧ q ∉ B ∧ p < q ∧ (p = i → j ≤ q)) ∨ (p ∈ X ∧ q ∈ X)

lemma Allowed.outside {p q : Fin m} (h : Allowed B X i j p q) (hd : Disjoint X B) :
    p ∉ B ∧ q ∉ B := by
  rcases h with ⟨hp, hq, _⟩ | ⟨hp, hq⟩
  · exact ⟨hp, hq⟩
  · exact ⟨disjoint_left.mp hd hp, disjoint_left.mp hd hq⟩

theorem no_exchange (hd : Disjoint X B) (he : π i = j)
    (hπ : ∀ p, p ≠ i → Good B (X ∪ B)ᶜ p (π p))
    (ρ : Perm (Fin m)) (hne : ρ i ≠ j)
    (hr : ∀ p, π p ≠ ρ p → Allowed B X i j p (ρ p)) : False := by
  have hi : π i ≠ ρ i := fun h => hne (h.symm.trans he)
  have descent (p : Fin m) (hp : p ≠ i) (h : π p ≠ ρ p) :
      p ∉ X ∧ π p ∉ X ∧ π p < p := by
    obtain ⟨q, hq⟩ := ρ.surjective (π p)
    have hqp : q ≠ p := fun e => h (e ▸ hq.symm)
    have hchange : π q ≠ ρ q := fun e => hqp (π.injective (e.trans hq))
    have hb : π p ∉ B := hq ▸ ((hr q hchange).outside hd).2
    rcases hπ p hp with h' | h' | ⟨hp', hπ', hlt, _⟩
    · exact (((hr _ h).outside hd).1 h').elim
    · exact (hb h').elim
    · exact ⟨fun h => mem_compl.mp hp' (mem_union_left _ h),
        fun h => mem_compl.mp hπ' (mem_union_left _ h), hlt⟩
  have hlt : (π i).val < (ρ i).val := by
    obtain ⟨p, hp⟩ := π.surjective (ρ i)
    have hpi : p ≠ i := fun e => hi (e ▸ hp)
    have hchange : π p ≠ ρ p := fun e => hpi (ρ.injective (e.symm.trans hp))
    have ho : ρ i ∉ X := hp ▸ (descent p hpi hchange).2.1
    rcases hr i hi with ⟨_, _, _, h⟩ | ⟨_, h⟩
    · rw [he]
      exact (show j < ρ i from lt_of_le_of_ne (h rfl) hne.symm)
    · exact (ho h).elim
  have hle (p : Fin m) (_ : p ∈ (univ : Finset (Fin m))) : (π p).val ≤ (ρ p).val := by
    by_cases hpi : p = i
    · exact hpi.symm ▸ hlt.le
    by_cases h : π p = ρ p
    · rw [h]
    obtain ⟨hp, _, h'⟩ := descent p hpi h
    rcases hr p h with ⟨_, _, hlt', _⟩ | ⟨h'', _⟩
    · exact (lt_trans h' hlt').le
    · exact (hp h'').elim
  have hsum := sum_lt_sum hle ⟨i, mem_univ _, hlt⟩
  rw [Equiv.sum_comp π Fin.val, Equiv.sum_comp ρ Fin.val] at hsum
  exact hsum.false

/-- There is a single setting of all entries outside T and the
target arc that projects the Hamiltonian predicate onto that arc.
The setting works simultaneously for every assignment to T. -/
theorem project (hi : i ∈ X) (hj : j ∈ X) (hij : i ≠ j)
    (hd : Disjoint X B) (h : X.card ≤ B.card)
    (he : finProdFinEquiv (i, j) ∉ T)
    (ht : ∀ p q, finProdFinEquiv (p, q) ∈ T → Allowed B X i j p q) :
    ∃ z : BitString (m*m), ∀ x, directedHamiltonian m
      (mix (insert (finProdFinEquiv (i, j)) T) x z) = x (finProdFinEquiv (i, j)) := by
  obtain ⟨π, hπ, heq, hg⟩ := prescribed hi hj hij hd h
  have havoid (p : Fin m) : finProdFinEquiv (p, π p) ∉ T := by
    intro hp
    by_cases hpi : p = i
    · exact he (by simpa [hpi, heq] using hp)
    have h' := ht p (π p) hp
    rcases hg p hpi with hb | hb | ⟨hv, _, hl, _⟩
    · exact (h'.outside hd).1 hb
    · exact (h'.outside hd).2 hb
    rcases h' with ⟨_, _, h'', _⟩ | ⟨h'', _⟩
    · exact hl.not_gt h''
    · exact mem_compl.mp hv (mem_union_left _ h'')
  refine ⟨matrixBits π, fun x => ?_⟩
  cases hx : x (finProdFinEquiv (i, j)) with
  | true =>
    apply directedHamiltonian_iff.mpr
    refine ⟨π, hπ, fun p => ?_⟩
    by_cases hp : p = i
    · simp [hp, heq, mix, hx]
    simp [mix, havoid p, matrixBits_finProdFinEquiv, hp]
  | false =>
    apply Bool.eq_false_iff.mpr
    intro hx'
    obtain ⟨ρ, _, hρ⟩ := directedHamiltonian_iff.mp hx'
    have hne : ρ i ≠ j := by
      intro hp
      have := hρ i
      simp [hp, mix, hx] at this
    apply no_exchange hd heq hg ρ hne
    intro p hp
    apply ht
    by_contra hm
    have hne' : finProdFinEquiv (p, ρ p) ≠ finProdFinEquiv (i, j) := by
      intro h'
      obtain ⟨hpi, hpj⟩ := Prod.mk.inj (finProdFinEquiv.injective h')
      exact hne (hpi ▸ hpj)
    have := hρ p
    simp [mix, hne', hm, matrixBits_finProdFinEquiv, hp] at this

end QGCT.Quantum.Triangle
