module

public import QGCT.Gap.ZoneDual

/-!
# Confinement with no loss for an attaining price

Every rational maximizer separately admits an exact finite
reserve-restoring execution entirely inside its closed sublevel
at the target.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Zone

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {D : Set (Pool n)} {p q : Pool n → ℚ} {r a : ℚ}

def interior (p : SubmodPrice n b) (s : ℕ) := {S | p.value S < s}

theorem interior_wall (p : SubmodPrice n b) (hb : 0 < b) (hs : 0 < s) :
    Wall (interior p s) (score p) (s/b) where
  initial := by change p.value (inputs n) < s; rwa [p.free]
  lower := fun ht he => lt_of_le_of_lt (p.mono he) ht
  legal := (feasible_iff _).mp (score_feasible p hb)
  zero := score_empty _
  positive := by positivity
  outside := fun _ he => div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (le_of_not_gt he)) (Nat.cast_nonneg _)

theorem exact_margin (p : SubmodPrice n b) (hb : 0 < b) (T : Pool n)
    (ht : (p.value T:ℝ)/b = maximumPrice T) :
    ∃ a : ℚ, 0 < a ∧ ((a:ℝ)+1)*maximumPrice T < (((p.value T+1:ℕ):ℚ)/b:ℚ) := by
  let z := p.value T
  refine ⟨1/(z+1),by positivity,?_⟩
  rw [← ht]
  push_cast
  change (1 / ((z:ℝ)+1) + 1) * (z / (b:ℝ)) < (z+1) / (b:ℝ)
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right (by positivity),add_mul,one_mul,
    add_comm _ (z:ℝ),add_lt_add_iff_left,one_div,inv_mul_eq_div]
  exact (div_lt_one (by positivity)).mpr (lt_add_one _)

theorem exact (p : SubmodPrice n b) (hb : 0 < b) (T : Pool n)
    (ht : (p.value T:ℝ)/b = maximumPrice T) :
    ∃ (Z : Multiset (Pool n)) (N c : ℕ),
      (∀ S ∈ Z, p.value S ≤ p.value T) ∧ 0 < N ∧
      Run (moves {S | p.value S ≤ p.value T}) (Z + N • {∅}) (Z + N • {T}) c ∧
      N*maximumPrice T = c := by
  obtain ⟨a,ha,hm⟩ := exact_margin p hb T ht
  obtain ⟨_,Z,N,c,_,hz,hn,hr,h₁,h₂,_⟩ :=
    (interior_wall p hb (Nat.succ_pos (p.value T))).certificate ha hm
  simp only [interior,Nat.lt_succ_iff] at hz hr
  refine ⟨Z,N,c,hz,hn,hr,le_antisymm h₁ ?_⟩
  rw [score_cast,ht] at h₂
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < a by exact_mod_cast ha)
  linarith only [h₂]

theorem exists_exact (T : Pool n) :
    ∃ b : ℕ, 0 < b ∧ ∃ p : SubmodPrice n b, (p.value T:ℝ)/b = maximumPrice T ∧
      ∃ (Z : Multiset (Pool n)) (N c : ℕ),
        (∀ S ∈ Z, p.value S ≤ p.value T) ∧ 0 < N ∧
        Run (moves {S | p.value S ≤ p.value T}) (Z + N • {∅}) (Z + N • {T}) c ∧
        N*maximumPrice T = c := by
  obtain ⟨b,hb,p,hp⟩ := maximumPrice_attained T
  exact ⟨b,hb,p,hp,exact p hb T hp⟩

end QGCT.Gap.Library.Zone
