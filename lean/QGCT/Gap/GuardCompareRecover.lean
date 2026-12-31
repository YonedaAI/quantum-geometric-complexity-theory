module

public import QGCT.Gap.GuardCompareCut

/-!
# Recovering old wires from comparison tests

The lower comparison is the new main term. The upper
comparison needs to be correct only when the lower one
vanishes. Both comparison gates are refunded, preserving
the whole old pool in the same program.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

open QGCT.Gap.PairTests.Isolation.Xor (Moves)

variable {p : Program signature (r+1) k} {a : BitString r} {w : Wire (r+1)}


theorem high_restrict (he : Set.EqOn w (high g) (full (low g)).zeros) :
    w ∘ Xor.pin false = g := by
  funext s
  simpa using he (low_exposed g s)

theorem high_not_flat (hg : ¬Static g) (he : Set.EqOn w (high g) (full (low g)).zeros) :
    ¬Flat (Xor.pin false) w := by
  intro h
  exact hg ⟨w (Xor.pin false (ground r)),(high_restrict he).symm.trans (funext h)⟩

theorem high_moves (ha : g a = false)
    (he : Set.EqOn w (high g) (full (low g)).zeros) : Moves w a := by
  have hn : Xor.pin true a ∈ (full (low g)).zeros := by
    change low g (Xor.pin true a) = false
    simp [ha]
  unfold Moves
  rw [he hn,he (low_exposed g a)]
  simp [ha]

theorem two_refund (hg : ¬Static g) (hf : low g ∈ available interpretation p)
    (hw : w ∈ available interpretation p)
    (he : Set.EqOn w (high g) (full (low g)).zeros) :
    2 ≤ refund (Xor.pin false) p := by
  obtain ⟨s,hs⟩ := nonstatic_values hg false
  obtain ⟨z,hz,hl⟩ := moving_drop hw (high_moves hs he) (high_not_flat hg he)
  have hn : low g ≠ z := by
    rintro rfl
    exact hl (by intro s; simp)
  let D := (drops (Xor.pin false) p).erase (fun _ => false)
  have hd : {low g,z} ⊆ D := insert_subset (low_drop hg hf) (singleton_subset_iff.mpr hz)
  have hh := card_le_card hd
  rwa [card_pair hn] at hh

def sides (g : Wire r) (U : Pool r) : Pool (r+1) := insert (high g) (copies U)

theorem high_varies (hg : ¬Static g) : Varies (full (low g)).zeros (high g) := by
  obtain ⟨s,hs⟩ := nonstatic_values hg false
  obtain ⟨t,ht⟩ := nonstatic_values hg true
  exact ⟨_,low_exposed g s,_,low_exposed g t,by simp [hs,ht]⟩

theorem sides_active (hg : ¬Static g) (hu : Moving U) :
    Active (full (low g)) (sides g U) := by
  intro w hw
  rcases Set.mem_insert_iff.mp hw with rfl|hw
  · exact high_varies hg
  exact exposed_active (low_exposed g) hu _ hw

theorem compare_recover (hg : ¬Static g) (hu : Moving U)
    (hp : Solves (full (low g)) (sides g U) p) :
    ∃ j, ∃ Q : Program signature r j, insert g U ⊆ available interpretation Q ∧
      j + 2 ≤ k ∧ Q.cost bcost + 2 ≤ p.cost bcost ∧ Q.cost notCost ≤ p.cost notCost := by
  obtain ⟨f,hf,hf'⟩ := hp.main
  rw [full_eq hf'] at hf
  obtain ⟨w,hw,he⟩ := hp.aux _ (Set.mem_insert _ _)
  have hd := two_refund hg hf hw he
  obtain ⟨j,Q,hQ,hk,hb,hn⟩ := restrict_program (Xor.pin_minor false) p
  refine ⟨j,Q,Set.insert_subset ?_ ?_,by omega,by omega,hn⟩
  · rw [← high_restrict he]
    exact hQ _ hw (Or.inl (high_not_flat hg he))
  intro u ha
  obtain ⟨y,hy,hy'⟩ := hp.aux _ (Set.mem_insert_of_mem _ ⟨u,ha,rfl⟩)
  have hh : y ∘ Xor.pin false = u := by
    funext s
    simpa [Xor.pin] using hy' (low_exposed g s)
  have hl : ¬Flat (Xor.pin false) y := by
    intro h
    exact hu u ha ⟨y (Xor.pin false (ground r)),hh.symm.trans (funext h)⟩
  exact hh ▸ (show y ∘ Xor.pin false ∈ available interpretation Q from hQ _ hy (Or.inl hl))

end QGCT.Gap.PairTests.Isolation.Guard
