module

public import QGCT.Refinement.Distance
public import QGCT.Masking.QueryVectorSupportRank

/-!
# A loss increment controls newly mismatching rows despite optimization
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Refinement

open Matrix Cslib
open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber

open QGCT.Transport
variable {n j k d : ℕ}
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H
local notation "V" => (Q → BitString n)
local notation "Index" => CosetSection H × BooleanFunction j × Gal(Extension K p l / K)
variable {F G : BitString n → BitString j}
set_option synthInstance.maxSize 1024

local notation "Γ" => Gal(Extension K p l / K)

def edits (T : Type*) [Fintype T] [DecidableEq T] (F G : BitString n → BitString j) :=
  #((loops (liftLabels T F) (liftLabels T G))ᶜ)

theorem edits_add :
    edits Q F G + #(loops F G) ^ Fintype.card Q = Fintype.card V := by
  rw [edits,← loops_card Q,card_compl]
  exact Nat.sub_add_cancel (card_le_univ _)

theorem loss_le_edits (hc : Counts F G) : loss h F G ≤ edits Q F G := by
  let E := loops (liftLabels Q F) (liftLabels Q G)
  have hw : LocalCode F G (silent Eᶜ) := by
    constructor
    · apply invariant_iff.mpr
      intro γ x hx i hi
      apply hx
      rw [mem_compl]
      exact mt (loops_fixed F G (MulAction.toPerm γ) i).mp (mem_compl.mp hi)
    · intro x hx b
      have eq (i : V) (hi : x i ≠ 0) : labels F i = labels G i := by
        apply (in_loops (liftLabels Q F) (liftLabels Q G) i).mp
        exact Classical.byContradiction fun he => hi (hx i (mem_compl.mpr he))
      constructor
      · intro hf i hi
        by_contra hn
        exact hn (hf i ((eq i hn).trans hi))
      · intro hg i hi
        by_contra hn
        exact hn (hg i ((eq i hn).symm.trans hi))
  have hu := code_bound h hc hw
  have hd := silent_dim Eᶜ
  change loss h F G ≤ #(Eᶜ)
  omega

theorem edits_le_loss (hc : Counts F G) : edits Q F G ≤ 2 * loss h F G := by
  obtain ⟨U,hu,he⟩ := (minimum h hc).1
  have hk := (label_support h hu).distance (Equiv.refl V)
  have hm : basisMap ℂ (Equiv.refl V) = 1 := by
    ext i j
    simp [basisMap_apply,Matrix.one_apply]
  rw [hm,he] at hk
  apply le_trans _ hk
  apply card_le_card
  intro i hi
  have hne := mt (in_loops (liftLabels Q F) (liftLabels Q G) i).mpr (mem_compl.mp hi)
  let _ : DecidableEq (Q → BitString j) := Classical.typeDecidableEq _
  rw [mem_filter]
  exact ⟨mem_univ _,hne⟩

theorem price_step {π : BitString j → BitString k} {w : BitString j → ℤ}
    (hc : Counts F G) (hs : BitSplit π w F G) :
    4 * loss h (π ∘ F) (π ∘ G) + edits Q F G ≤
      4 * loss h F G + edits Q (π ∘ F) (π ∘ G) := by
  obtain ⟨W,⟨hw,ha⟩,hd⟩ := code_maximum h hc
  obtain ⟨U,hu,hstable,hgain⟩ := increment (T:=Q) hs (W:=W) ha
  have hi : Invariant U := invariant_iff.mpr fun γ => hstable _ (invariant_iff.mp hw γ)
  have hk := code_bound h (compose_counts hc π) (W:=U) ⟨hi,hu⟩
  have h₁ := edits_add (H:=H) (F:=F) (G:=G)
  have h₂ := edits_add (H:=H) (F:=π ∘ F) (G:=π ∘ G)
  omega
end QGCT.Refinement
