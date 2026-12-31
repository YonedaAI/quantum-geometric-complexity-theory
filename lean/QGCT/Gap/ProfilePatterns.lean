module

public import QGCT.Gap.ProfileRegular

/-!
# Profiles as finite sets of patterns

One witness per observed pattern suffices to generate a profile.
The negative square of the missing pattern count has a strict
submodular inequality on incomparable profiles.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n d : ℕ} {S T : Pool n}

abbrev Pattern (n d : ℕ) := (Fin d → BitString n) × BitString d

def patternCount (n d : ℕ) := 2^((n+1)*d)

def patterns (d : ℕ) (S : Pool n) : Finset (Pattern n d) :=
  univ.filter (fun z => z.2 ∈ profile z.1 S)

@[simp] theorem mem_patterns (z : Pattern n d) :
    z ∈ patterns d S ↔ z.2 ∈ profile z.1 S := by simp [patterns]

theorem patterns_bound (d : ℕ) (S : Pool n) : (patterns d S).card ≤ patternCount n d := by
  apply (card_le_univ _).trans
  simp [Pattern,BitString,patternCount,← pow_mul,← pow_add,add_mul]

theorem patterns_mono (d : ℕ) : Monotone (patterns (n := n) d) := by
  intro S T h z hz
  exact (mem_patterns z).mpr (Set.image_mono h ((mem_patterns _).mp hz))

@[simp] theorem patterns_union (d : ℕ) (S T : Pool n) :
    patterns d (S ∪ T) = patterns d S ∪ patterns d T := by
  ext z
  simp [profile,Set.image_union]

theorem patterns_subset : patterns d S ⊆ patterns d T ↔ S ⊆ hull d T := by
  constructor
  · intro h f hf x
    exact (mem_patterns (x,f ∘ x)).mp (h ((mem_patterns _).mpr ⟨f,hf,rfl⟩))
  intro h z hz
  obtain ⟨f,hf,he⟩ := (mem_patterns _).mp hz
  exact (mem_patterns _).mpr (he ▸ h hf z.1)

theorem generators (d : ℕ) (S : Pool n) :
    ∃ U : Finset (BooleanFunction n), (U : Pool n) ⊆ S ∧ S ⊆ hull d (U : Pool n) ∧
      U.card ≤ patternCount n d := by
  have hw (z : ↥(patterns d S)) : ∃ f ∈ S, f ∘ z.val.1 = z.val.2 :=
    (mem_patterns _).mp z.property
  choose f hf he using hw
  refine ⟨univ.image f,?_,?_,card_image_le.trans ?_⟩
  · intro g hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    exact hf i
  · intro g hg x
    let i : ↥(patterns d S) := ⟨(x,g ∘ x),(mem_patterns _).mpr ⟨g,hg,rfl⟩⟩
    exact ⟨f i,mem_image_of_mem _ (mem_univ i),he i⟩
  simpa using patterns_bound d S

def curve (m k : ℕ) := m^2 - (m-k)^2

theorem curve_mono (m : ℕ) : Monotone (curve m) := by
  intro x y h
  exact Nat.sub_le_sub_left (Nat.pow_le_pow_left (Nat.sub_le_sub_left h _) _) _

theorem curve_strict {a b i u m : ℕ} (ha : a < u) (hb : b < u)
    (hs : u+i ≤ a+b) (hm : u ≤ m) :
    curve m u + curve m i + 2 ≤ curve m a + curve m b := by
  have hsq := Nat.pow_le_pow_left (show (m-u)+(u-a)+(u-b) ≤ m-i by omega) 2
  have he : (m-a)^2 + (m-b)^2 + 2 ≤ (m-u)^2 + (m-i)^2 := by
    rw [show m-a = (m-u)+(u-a) by omega,show m-b = (m-u)+(u-b) by omega]
    have hp := Nat.mul_pos (show 0 < u-a by omega) (show 0 < u-b by omega)
    nlinarith only [hsq,hp]
  have hl (j : ℕ) := Nat.pow_le_pow_left (Nat.sub_le m j) 2
  unfold curve
  have := hl u
  have := hl i
  omega

def patternCharge (d : ℕ) (S : Pool n) :=
  curve (patternCount n d) (patterns d S).card

theorem patternCharge_mono (d : ℕ) : Monotone (patternCharge (n := n) d) :=
  fun _ _ h => curve_mono _ (card_le_card (patterns_mono _ h))

theorem patternCharge_strict (hs : ¬ S ⊆ hull d T) (ht : ¬ T ⊆ hull d S) :
    patternCharge d (S ∪ T) + patternCharge d (S ∩ T) + 2 ≤
      patternCharge d S + patternCharge d T := by
  have hu := patterns_bound d (S ∪ T)
  rw [patterns_union] at hu
  simp only [patternCharge,patterns_union]
  apply curve_strict _ _ _ hu
  · exact card_lt_card ⟨subset_union_left,fun h => ht (patterns_subset.mp
      (subset_union_right.trans h))⟩
  · exact card_lt_card ⟨subset_union_right,fun h => hs (patterns_subset.mp
      (subset_union_left.trans h))⟩
  rw [← card_union_add_card_inter (patterns d S) (patterns d T)]
  exact Nat.add_le_add_left (card_le_card (subset_inter
    (patterns_mono _ Set.inter_subset_left) (patterns_mono _ Set.inter_subset_right))) _

end QGCT.Gap.Slices
