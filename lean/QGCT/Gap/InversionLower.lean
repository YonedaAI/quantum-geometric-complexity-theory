module

public import QGCT.Gap.HeapCharge

/-!
# Sharp inversion prices at all decreases

Use one maximizing chain for the requested pool. With h drops, put
m=floor(log₂(h+1)), B=max(1,ceil(h/2)) and t=h+1−2^m. The tree
charge capped at 2B gives a submodular price of m+t/B NOT gates.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b h N : ℕ} {xs : List (BitString n)} {S : Pool n}

def slots (h : ℕ) := max 1 ((h+1)/2)
def level (h : ℕ) := Nat.log 2 (h+1)
def excess (h : ℕ) := h+1 - 2^level h

theorem slots_pos (h : ℕ) : 0 < slots h := by unfold slots; omega

theorem slots_cover (h : ℕ) : h ≤ 2*slots h := by unfold slots; omega

theorem slots_pow (h : ℕ) : slots h ≤ 2^level h := by
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (h+1)
  rw [pow_succ] at hh
  unfold slots level
  omega

theorem level_le (h : ℕ) : 2^level h ≤ h+1 := Nat.pow_log_le_self 2 (by omega)

theorem pow_slots (h : ℕ) : 2^level h ≤ 2*slots h := by
  have hh := level_le h
  cases he : level h with
  | zero => simp only [pow_zero]; have := slots_pos h; omega
  | succ k =>
    rw [he,pow_succ] at hh
    rw [pow_succ]
    unfold slots
    omega

theorem excess_slots (h : ℕ) : excess h ≤ slots h := by
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (h+1)
  rw [pow_succ] at hh
  unfold excess level slots
  omega

theorem slots_mem {i : ℕ} (hi : i < slots h) (ht : 0 < excess h) : 2*i < h := by
  have hp : h ≠ 0 := by rintro rfl; simp [excess,level] at ht
  unfold slots at hi
  omega

theorem exact_charge (h : ℕ) :
    treeCharge (slots h) h = level h * slots h + excess h :=
  tree_endpoint (slots_pos h) (slots_pow h) (pow_slots h) (level_le h)

def cappedPrice (b : ℕ) (h : xs.IsChain (· ≤ ·)) : SubmodPrice n b where
  value S := min (treeCharge b (drops xs S)) (treeCharge b (2*b))
  mono _ _ hs := min_le_min_right _ ((tree_strict b).monotone (drops_mono xs hs))
  free := by
    rw [drops_free h,tree_zero,zero_min]
    rintro _ ⟨i,rfl⟩ _ _ he
    exact he i
  submod S T := by
    have hs := (tree_strict b).monotone (drops_mono xs (Set.inter_subset_left (s := S) (t := T)))
    have ht := (tree_strict b).monotone (drops_mono xs (Set.inter_subset_right (s := S) (t := T)))
    have hu := tree_square b (drops_mono xs Set.inter_subset_left)
      (drops_mono xs Set.subset_union_left) (drops_square xs S T)
    omega
  step S o v hv := tree_step (drops_step xs S o v hv) _

theorem capped_inversion (b : ℕ) (h : xs.IsChain (· ≤ ·)) :
    InversionPrice (cappedPrice b h) := by
  constructor
  · intro S T hs
    change min (treeCharge b (drops xs S)) _ = min (treeCharge b (drops xs T)) _
    rw [← drops_hull xs S,profile_eq_iff.mp hs,drops_hull]
  change min (treeCharge b (drops xs (monotonePool n))) _ = 0
  rw [drops_free h (fun _ hf => hf),tree_zero,zero_min]

theorem capped_certificate (heq : decrease (panel S) = h) :
    ∃ p : SubmodPrice n (slots h), NotOnly p ∧ p.value S = level h * slots h + excess h := by
  obtain ⟨xs,_,hc,he⟩ := exists_strict_chain_decrease (panel S)
  have ht : xs.IsChain (· ≤ ·) := hc.imp fun _ _ h => h.le
  refine ⟨cappedPrice (slots h) ht,(capped_inversion _ ht).notOnly,?_⟩
  change min (treeCharge (slots h) (drops xs S)) (treeCharge (slots h) (2*slots h)) = _
  rw [show drops xs S = h from he.trans heq,
    min_eq_left ((tree_strict _).monotone (slots_cover h)),exact_charge]

theorem sharp_batch_lower (heq : decrease (panel S) = h) (N : ℕ) :
    N*level h*slots h + N*excess h ≤ Batch.cost (inversionRules n) ∅ S N * slots h := by
  obtain ⟨p,hp,he⟩ := capped_certificate heq
  have hh := inversion_reserve hp (slots_pos h) ((cost_spec (weighted_access notCost n) S N).left 0)
  rw [he,mul_add,← Nat.mul_assoc] at hh
  exact hh

end QGCT.Gap.Slices
