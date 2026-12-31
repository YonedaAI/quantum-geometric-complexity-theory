module

public import QGCT.Gap.TourRate

/-!
# A round for each block

In each round process one fresh vertex per color. The induction
never fixes the relative order of the colors or a particular
choice of pivot inside its block.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Tour

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics Hamilton
open QGCT.Gap.Slices.Cut.Cover

variable {m k : ℕ} {C : Fin m → Fin k} {H S A : Finset (Fin m)}
  {u v i j a : Fin m} {g : Fin k} {t : Fin m → Fin m} {σ : Equiv.Perm (Fin m)}

variable {M : Mask m} {q d : ℕ} {J : Finset (Fin k)} {r : ℝ}

def EvenCount (C : Fin m → Fin k) (H : Finset (Fin m)) (d : ℕ) :=
  ∀ g, (part C H g).card = d

def Boundary (C : Fin m → Fin k) (H : Finset (Fin m)) (d : ℕ) (J : Finset (Fin k)) :=
  ∀ g, (part C H g).card = if g ∈ J then d else d+1

theorem Boundary.next (h : Boundary C H d (insert g J)) (hg : g ∉ J)
    (hu : u ∈ fresh C H g) : Boundary C (insert u H) d J := by
  obtain ⟨hu,hc⟩ := mem_fresh.mp hu
  intro i
  rw [part_insert,hc]
  by_cases he : g = i
  · subst i
    rw [ite_eq_left rfl,card_insert_of_notMem (by simp [hu]),h]
    simp [hg]
  rw [ite_eq_right he,h]
  simp [Ne.symm he]

theorem Wide.round (h : Wide C q) (hd : d < 3*q)
    (hf : ∀ H M, EvenCount C H (d+1) → Clear C H M → Score (test M) r)
    (hj : Boundary C H d J) (hc : Clear C H M) :
    Score (test M) (r + J.card*(2*((k:ℝ)-1)*bonus q d)) := by
  induction J using Finset.induction_on generalizing H M with
  | empty =>
    have he : EvenCount C H (d+1) := by simpa [EvenCount,Boundary] using hj
    simpa using hf H M he hc
  | @insert g J hg ih =>
    have hh : ∀ i, (part C H i).card ≤ d+1 := by
      intro i
      rw [hj]; split <;> omega
    have hs := h.space fun i => (hh i).trans hd
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (fresh C H g).card by have := hs g; omega)
    have hu' := (mem_fresh.mp hu).1
    have hp := pivot hs hu' (h.rate hd hh)
      (fun _ hM => ih (hj.next hg hu) hM) hc
    rw [card_insert_of_notMem hg,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
    exact hp

def target (k q d : ℕ) : ℝ :=
  (k:ℝ)*(k-1)*((3*(q:ℝ)+4)^2+2*((∑ j ∈ range (3*q), bonus q j)-
    (∑ j ∈ range d, bonus q j)))-1

theorem target_next (k q d : ℕ) :
    target k q d = target k q (d+1) + k*(2*((k:ℝ)-1)*bonus q d) := by
  unfold target
  rw [sum_range_succ]
  ring

theorem Wide.rounds (h : Wide C q) (hk : 2 ≤ k) (hd : d ≤ 3*q)
    (he : EvenCount C H d) (hc : Clear C H M) : Score (test M) (target k q d) := by
  induction hd using Nat.decreasingInduction generalizing H M with
  | self =>
    have hs := h.space (H := H) (fun i => (he i).le)
    have hf : ∀ g, 3*q+4 ≤ (fresh C H g).card := by
      intro g
      have hh := h g
      unfold width at hh
      have h₁ := fresh_card C H g
      rw [he g] at h₁
      omega
    simpa [target] using tail_score hs hc hk (by omega) hf
  | of_succ d hd ih =>
    have hb : Boundary C H d univ := by simpa [EvenCount,Boundary] using he
    have hh := h.round hd (fun _ _ e c => ih e c) hb hc
    rw [card_fin] at hh
    rw [target_next]
    exact hh

theorem Wide.initial (h : Wide C q) (hk : 2 ≤ k) :
    Score (directedHamiltonian m) (target k q 0) := by
  exact h.rounds (M := fun _ => none) (H := ∅) hk (Nat.zero_le _)
    (by simp [EvenCount]) (by simp [Clear])

end QGCT.Gap.Slices.Cut.Tour
