module

public import QGCT.Gap.ProfilePolynomial
public import QGCT.Voting.Prices

/-!
# Submodular prices with small charges for invisible insertions

Add one gate unit per non-input wire and truncate. Before saturation,
every invisible insertion has a short majority witness. Rescaling the
gate budget gives any requested positive tolerance. All singletons
are preserved simultaneously up to the common truncation and scaling.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open QGCT.Balance QGCT.Voting

variable {n d b t : ℕ} {S T : Pool n} {f : BooleanFunction n}

/-- The charge for an invisible insertion is at most one (t+1)-st of a gate. -/
def Sensitive (d t : ℕ) (p : SubmodPrice n b) : Prop :=
  ∀ S f, f ∈ hull d S → (t+1)*p.value (insert f S) ≤ (t+1)*p.value S + b

theorem ProfileInvariant.sensitive {p : SubmodPrice n b} (h : ProfileInvariant d p.value)
    (t : ℕ) : Sensitive d t p := by
  intro S f hf
  have hh : insert f S ⊆ hull d S := Set.insert_subset hf (hull_extensive _ _)
  have hu := p.mono hh
  rw [h.hull_eq] at hu
  exact (Nat.mul_le_mul_left _ hu).trans (Nat.le_add_right _ _)

theorem Sensitive.exact {p : SubmodPrice n b} (h : Sensitive d b p) :
    ProfileInvariant d p.value := by
  have ins (U : Pool n) (g : BooleanFunction n) (hg : g ∈ hull d U) :
      p.value (insert g U) ≤ p.value U := by
    by_contra! hh
    have ht := Nat.mul_le_mul_left (b+1) hh
    rw [Nat.mul_succ] at ht
    have hw := h U g hg
    omega
  have add (S : Pool n) (U : Finset (BooleanFunction n)) (hu : (U : Pool n) ⊆ hull d S) :
      p.value ((U : Pool n) ∪ S) ≤ p.value S := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert g U _ ih =>
      rw [coe_insert,Set.insert_union]
      exact (ins _ _ (hull_mono d Set.subset_union_right (hu (mem_insert_self g U)))).trans
        (ih fun _ hx => hu (mem_insert_of_mem hx))
  have he (S : Pool n) : p.value (hull d S) = p.value S := by
    have hh := add S (hull d S).toFinset (by simp)
    rw [Set.coe_toFinset,Set.union_eq_self_of_subset_right (hull_extensive _ _)] at hh
    exact le_antisymm hh (p.mono (hull_extensive _ _))
  intro S T hs
  rw [← he S,profile_eq_iff.mp hs,he]

theorem profile_invariant_iff {p : SubmodPrice n b} :
    ProfileInvariant d p.value ↔ Sensitive d b p :=
  ⟨fun h => h.sensitive b,Sensitive.exact⟩

theorem Sensitive.unit {p : SubmodPrice n b} (h : Sensitive d t p)
    (hf : f ∈ hull d S) : p.value (insert f S) ≤ p.value S + b := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos t)
  rw [mul_add]
  exact (h S f hf).trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos t)) _)

theorem Sensitive.ceiling {p : SubmodPrice n b} (h : Sensitive d t p)
    (f : BooleanFunction n) (hn : 0 < n) : p.value {f} ≤ (libraryCost n d + 1)*b := by
  obtain ⟨U,_,hc,hu⟩ := small_library n d hn
  have hs : f ∈ hull d (U : Pool n) := mem_hull.mpr (hc f)
  rw [Nat.succ_mul]
  exact (p.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))).trans
    ((h.unit hs).trans (Nat.add_le_add_right
      ((p.value_le _).trans (Nat.mul_le_mul_right _ hu)) _))

theorem GateBudget.recover {p : Pool n → ℕ} (hp : GateBudget p b)
    (h : f ∈ hull d S) (hs : 2*S.toFinset.card ≤ 2^d) :
    p (insert f S) ≤ p S + voteCost n d * b := by
  obtain ⟨v,hv,rfl⟩ := recover_votes h hs
  let a := fun x i => v i x
  let g := majority (n := voteCount n d) (fun i : Fin (voteCount n d) => fun x => x i)
  obtain ⟨c,hc,he⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single g)
  have hl : c.size ≤ voteCost n d := he.le.trans (projection_majority _)
  have hu : insert (majority v) S ⊆ interpreted S a (available interpretation c.program) := by
    refine Set.insert_subset ?_ Set.subset_union_left
    exact Or.inr ⟨g,⟨c.outputs 0,funext fun x => congrFun (hc x) 0⟩,rfl⟩
  exact (hp.mono hu).trans ((hp.program a hv c.program).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _))

theorem paid_size (S : Pool n) : S.toFinset.card ≤ (paid S).card + n := by
  have hh : S.toFinset ⊆ paid S ∪ projections n := by
    intro f hf
    by_cases he : f ∈ projections n
    · exact mem_union_right _ he
    exact mem_union_left _ (mem_sdiff.mpr ⟨hf,he⟩)
  exact (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans (by simp)) _))

theorem paid_step (S : Pool n) (f : BooleanFunction n) :
    (paid (insert f S)).card ≤ (paid S).card + 1 := by
  apply le_trans _ (card_insert_le f (paid S))
  apply card_le_card
  intro g hg
  simp only [mem_paid,Set.mem_insert_iff,mem_insert] at hg ⊢
  tauto

def augmented (p : SubmodPrice n b) (S : Pool n) := p.value S + (paid S).card*b

theorem augmented_mono (p : SubmodPrice n b) : Monotone (augmented p) := by
  intro S T h
  exact Nat.add_le_add (p.mono h) (Nat.mul_le_mul_right _ (card_le_card (paid_mono h)))

theorem augmented_square (p : SubmodPrice n b) (S T : Pool n) :
    augmented p (S ∪ T) + augmented p (S ∩ T) ≤ augmented p S + augmented p T := by
  unfold augmented
  rw [paid_union,paid_inter,add_add_add_comm,← add_mul,card_union_add_card_inter,add_mul]
  have hh := p.submod S T
  omega

theorem augmented_step (p : SubmodPrice n b) {c : ℕ} (f : BooleanFunction n)
    (hs : p.value (insert f S) ≤ p.value S + c*b) :
    augmented p (insert f S) ≤ augmented p S + (c+1)*b := by
  have hh := Nat.mul_le_mul_right b (paid_step S f)
  rw [Nat.succ_mul] at hh ⊢
  unfold augmented
  omega

def cutoff (n d : ℕ) := 2^(min n d)/2 - n

def multiplier (n d t : ℕ) := (t+1)*(voteCost n (min n d)+1)

theorem multiplier_two (n d t : ℕ) : 2 ≤ multiplier n d t :=
  le_trans (show 2 ≤ voteCost n (min n d)+1 by unfold voteCost; omega)
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos t))

def regular (d t : ℕ) (p : SubmodPrice n b) : SubmodPrice n (multiplier n d t*b) where
  value S := min (augmented p S) (cutoff n d*b)
  mono _ _ h := min_le_min_right _ (augmented_mono p h)
  free := by simp [augmented,paid_inputs,p.free]
  submod S T := by
    have hs := augmented_mono p (Set.inter_subset_left (s := S) (t := T))
    have ht := augmented_mono p (Set.inter_subset_right (s := S) (t := T))
    have hh := augmented_square p S T
    omega
  step S o v hv := by
    have hh := augmented_step p (c := 1) (applyGate o v)
      (by simpa only [one_mul] using p.step S o v hv)
    have hu := Nat.mul_le_mul_right b (multiplier_two n d t)
    omega

theorem regular_sensitive (d t : ℕ) (p : SubmodPrice n b) :
    Sensitive d t (regular d t p) := by
  intro S f hf
  change (t+1)*min (augmented p (insert f S)) (cutoff n d*b) ≤
    (t+1)*min (augmented p S) (cutoff n d*b) + multiplier n d t*b
  by_cases hh : cutoff n d ≤ (paid S).card
  · have hs : cutoff n d*b ≤ augmented p S :=
      (Nat.mul_le_mul_right _ hh).trans (Nat.le_add_left _ _)
    rw [min_eq_right hs]
    exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.le_add_right _ _)
  have hu : 2*S.toFinset.card ≤ 2^min n d := by
    have hl := paid_size S
    unfold cutoff at hh
    omega
  have hw := (submod_budget p).recover (hull_antitone (min_le_right n d) S hf) hu
  have he := augmented_step p f hw
  have hv : min (augmented p (insert f S)) (cutoff n d*b) ≤
      min (augmented p S) (cutoff n d*b) + (voteCost n (min n d)+1)*b := by omega
  rw [multiplier,Nat.mul_assoc,← mul_add]
  exact Nat.mul_le_mul_left _ hv

theorem regular_lower (d t : ℕ) (p : SubmodPrice n b) (S : Pool n) :
    min (p.value S) (cutoff n d*b) ≤ (regular d t p).value S :=
  min_le_min_right _ (Nat.le_add_right _ _)

end QGCT.Gap.Slices
