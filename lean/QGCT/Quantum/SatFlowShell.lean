module

public import QGCT.Quantum.SatFlowAsymmetry

/-!
# Two adjacent Hamming layers and their internal edges
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open QGCT.Quantum.Unbranched

variable {R P : Finset (Pins C)} {v w : Pins C}

open Function

def ones (x : BitString n) := univ.filter fun i => x i = true

def shell (n : ℕ) := univ.filter fun x : BitString n =>
  (ones x).card = n/2 ∨ (ones x).card = n/2+1

def directions (x : BitString n) : Finset (Fin n) :=
  if (ones x).card = n/2 then univ.filter (fun i => ¬ x i = true) else ones x

@[simp] lemma mem_shell :
    x ∈ shell n ↔ (ones x).card = n/2 ∨ (ones x).card = n/2+1 := by simp [shell]

@[simp] lemma mem_ones {i : Fin n} : i ∈ ones x ↔ x i = true := by simp [ones]

lemma shell_pos (n : ℕ) : 0 < (shell n).card := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (show n/2 ≤ (univ : Finset (Fin n)).card by simp;omega)
  let x : BitString n := fun i => decide (i ∈ s)
  have hx : ones x = s := by ext i;simp [x]
  exact card_pos.mpr ⟨x,mem_shell.mpr (.inl (hx ▸ hs))⟩

lemma directions_count (h : x ∈ shell n) : n ≤ 2*(directions x).card := by
  have h₀ := mem_shell.mp h
  have h₁ : (ones x).card + (univ.filter (fun i => ¬ x i = true)).card = n := by
    rw [ones,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
  unfold directions
  split <;> omega

lemma shell_update {i : Fin n} (h : x ∈ shell n) (hi : i ∈ directions x) :
    update x i (!(x i)) ∈ shell n := by
  rw [mem_shell]
  unfold directions at hi
  split at hi
  · rename_i hc
    have hu : x i ≠ true := (mem_filter.mp hi).2
    have he : ones (update x i (!(x i))) = insert i (ones x) := by
      ext j
      by_cases eq : j = i
      · subst j;simp [hu]
      simp [eq]
    right
    rw [he,card_insert_of_notMem (mt mem_ones.mp hu),hc]
  rename_i hc
  have he : ones (update x i (!(x i))) = (ones x).erase i := by
    ext j
    by_cases eq : j = i
    · subst j;simp [mem_ones.mp hi]
    simp [eq]
  left
  rw [he]
  have := card_erase_add_one hi
  have := mem_shell.mp h
  omega

lemma shell_edges {K : Type} {θ : BitString n → K}
    (h : ∀ x i, θ x ≠ θ (update x i (!(x i)))) :
    (shell n).card * n ≤ 2*(boundary θ (shell n)).card := by
  let D := (shell n).sigma (α:=fun _ => Fin n) directions
  have hD : (shell n).card * n ≤ 2*D.card := by
    unfold D
    rw [card_sigma,mul_sum]
    have hu := sum_le_sum fun x hx => directions_count (n:=n) (x:=x) hx
    simpa [sum_const,smul_eq_mul] using hu
  refine hD.trans (Nat.mul_le_mul_left 2 ?_)
  refine card_le_card_of_injOn (fun z => turn (z.1,z.2)) ?_ ?_
  · intro z hz
    obtain ⟨hx,hi⟩ := mem_sigma.mp hz
    exact mem_boundary.mpr ⟨hx,shell_update hx hi,hammingDist_update_of_ne (by simp [turn]),h _ _⟩
  intro z _ y _ he
  have he' := turn_inj he
  exact Sigma.ext (congrArg Prod.fst he') (heq_of_eq (congrArg Prod.snd he'))

end QGCT.Quantum.SatFlow
