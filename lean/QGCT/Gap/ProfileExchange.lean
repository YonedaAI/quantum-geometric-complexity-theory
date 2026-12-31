module

public import QGCT.Gap.ProfileProjection

/-!
# Exchange batches with invisible insertions

A mixed run records paid gates and invisible single-wire insertions
separately. Its interpretation at any two integer costs is exactly
the corresponding finite exchange system.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n d a z g r c : ℕ} {A B : Multiset (Pool n)}

def scaleMove (a : ℕ) (m : Move (Pool n)) : Move (Pool n) :=
  ⟨m.take,m.give,a*m.cost⟩

def hiddenMove (z : ℕ) (S : Pool n) (f : BooleanFunction n) : Move (Pool n) :=
  ⟨{S},{insert f S},z⟩

def profileRules (n d a z : ℕ) : Rules (Pool n) :=
  (rules n).image (scaleMove a) ∪
    (univ.biUnion fun S => (hull d S).toFinset.image (hiddenMove z S))

theorem mem_profileRules (m : Move (Pool n)) :
    m ∈ profileRules n d a z ↔ (∃ e ∈ rules n, scaleMove a e = m) ∨
      (∃ S, ∃ f ∈ hull d S, hiddenMove z S f = m) := by simp [profileRules]

theorem profile_conservative (n d a z : ℕ) : Conservative (profileRules n d a z) := by
  intro m hm
  rcases (mem_profileRules _).mp hm with ⟨e,he,rfl⟩ | ⟨S,f,_,rfl⟩
  · exact conservative n e he
  simp [hiddenMove]

inductive Mixed (d : ℕ) : Multiset (Pool n) → Multiset (Pool n) → ℕ → ℕ → Prop where
  | refl (A : Multiset (Pool n)) : Mixed d A A 0 0
  | step (m : Move (Pool n)) (hm : m ∈ rules n) (Z : Multiset (Pool n))
      {B : Multiset (Pool n)} {g r : ℕ} (rest : Mixed d (m.give + Z) B g r) :
      Mixed d (m.take + Z) B (m.cost+g) r
  | hidden (S : Pool n) (f : BooleanFunction n) (hf : f ∈ hull d S) (Z : Multiset (Pool n))
      {B : Multiset (Pool n)} {g r : ℕ} (rest : Mixed d ({insert f S} + Z) B g r) :
      Mixed d ({S} + Z) B g (r+1)

theorem mixed_of_run (d : ℕ) (h : Run (rules n) A B g) : Mixed d A B g 0 := by
  induction h with
  | refl => exact .refl _
  | cons m hm Z _ ih => exact .step m hm Z ih

theorem Mixed.weighted (h : Mixed d A B g r) (a z : ℕ) :
    Run (profileRules n d a z) A B (a*g+z*r) := by
  induction h with
  | refl => simp only [mul_zero,add_zero]; exact .refl _
  | step m hm Z _ ih =>
    rw [mul_add,add_assoc]
    exact .cons (scaleMove a m) ((mem_profileRules _).mpr (Or.inl ⟨m,hm,rfl⟩)) Z ih
  | hidden S f hf Z _ ih =>
    rw [Nat.mul_succ,← add_assoc,add_comm _ z]
    exact .cons (hiddenMove z S f) ((mem_profileRules _).mpr (Or.inr ⟨S,f,hf,rfl⟩)) Z ih

theorem run_mixed_iff :
    Run (profileRules n d a z) A B c ↔ ∃ g r, Mixed d A B g r ∧ a*g+z*r = c := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,0,.refl _,by simp⟩
    | cons m hm Z _ ih =>
      obtain ⟨g,r,hr,rfl⟩ := ih
      rcases (mem_profileRules _).mp hm with ⟨e,he,rfl⟩ | ⟨S,f,hf,rfl⟩
      · exact ⟨_,_,.step e he Z hr,by simp only [scaleMove,mul_add,add_assoc]⟩
      exact ⟨_,_,.hidden S f hf Z hr,by simp only [hiddenMove]; ring⟩
  rintro ⟨g,r,h,rfl⟩
  exact h.weighted _ _

theorem profile_access (n d a z : ℕ) : Access (profileRules n d a z) ∅ where
  prepare S := ⟨_,(mixed_of_run d (pool_run S)).weighted _ _⟩
  reset S := by
    simpa only [mul_zero,add_zero] using
      (mixed_of_run d (discard_run (Set.empty_subset S))).weighted a z

theorem profile_batch_exact (d a z : ℕ) (S : Pool n) (N : ℕ) :
    ∃ g r, Mixed d (N • {∅}) (N • {S}) g r ∧
      a*g+z*r = Batch.cost (profileRules n d a z) ∅ S N :=
  run_mixed_iff.mp (cost_spec (profile_access n d a z) S N)

end QGCT.Gap.Slices
