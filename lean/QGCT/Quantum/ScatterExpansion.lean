module

public import QGCT.Quantum.ScatterBad

/-!
# Sixteen permutations expand every split simultaneously

Each fixed set of size s at most half the universe has failure
probability at most (s/n)^(4s). Summing by size gives total probability
strictly below one, with no asymptotic step.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv

namespace QGCT.Quantum.Scatter

variable {U : Type} [Fintype U] [DecidableEq U] {S T X Y : Finset U}

abbrev Family (U : Type) := Fin 16 → Perm U

def deficient (S : Finset U) : Finset (Family U) :=
  Fintype.piFinset (fun _ => bad S)

def failed (U : Type) [DecidableEq U] [Fintype U] (s : ℕ) :=
  ((univ : Finset U).powersetCard s).biUnion deficient

lemma estimate {s n : ℕ} (hs : 2*s ≤ n) (hn : 0 < n) :
    (n.choose s:ℝ) * (s/(n:ℝ))^(4*s) ≤ (1/2:ℝ)^s := by
  let p := s/(n:ℝ)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1/2 := by
    rw [show p = _ from rfl,div_le_div_iff₀ hn' (by norm_num),one_mul,mul_comm]
    exact_mod_cast hs
  rw [show 4*s = s + 3*s by omega,pow_add,← mul_assoc,pow_mul]
  apply (mul_le_mul (choices hn (by omega)) (pow_le_pow_left₀
    (by positivity) (pow_le_pow_left₀ hp hp' 3) s) (by positivity) (by positivity)).trans
  rw [← mul_pow]
  norm_num

lemma failed_bound {s : ℕ} (hs : 2*s ≤ Fintype.card U) (hn : 0 < Fintype.card U) :
    ((failed U s).card:ℝ) ≤ (Fintype.card (Family U):ℝ)*(1/2:ℝ)^s := by
  let L := (univ : Finset U).powersetCard s
  let A := (Fintype.card (Perm U):ℝ)^16
  let p := s/(Fintype.card U:ℝ)
  have he : (Fintype.card (Family U):ℝ) = A := by simp [Family,A]
  calc
    _ ≤ (↑(∑ S ∈ L, (deficient S).card):ℝ) := by exact_mod_cast card_biUnion_le
    _ = ∑ S ∈ L, ((deficient S).card:ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _ ∈ L, A*p^(4*s) := by
      refine sum_le_sum fun S hS => ?_
      obtain ⟨_,rfl⟩ := mem_powersetCard.mp hS
      simpa [A,p,deficient,Fintype.card_piFinset] using bad_power S hs hn
    _ = A*((Fintype.card U).choose s * p^(4*s)) := by
      rw [sum_const,nsmul_eq_mul]
      simp only [L,card_powersetCard,card_univ]
      ring
    _ ≤ _ := by rw [he]; exact mul_le_mul_of_nonneg_left (estimate hs hn) (by unfold A; positivity)

lemma geom_half (k : ℕ) : ∑ i ∈ range k, (1/2:ℝ)^(i+1) < 1 := by
  simp only [pow_succ,← sum_mul]
  linarith [geom_sum_mul (1/2:ℝ) k,show (0:ℝ) < (1/2:ℝ)^k by positivity]

theorem expands (U : Type) [Fintype U] [DecidableEq U] :
    ∃ P : Family U, ∀ S : Finset U, 2*S.card ≤ Fintype.card U →
      ∃ j, S.card ≤ 8*(escape S (P j)).card := by
  let n := Fintype.card U
  let T := Fintype.card (Family U)
  let F := (range (n/2)).biUnion (fun i => failed U (i+1))
  have hT : (0:ℝ) < T := by exact_mod_cast (Fintype.card_pos (α:=Family U))
  have hF : F.card < (univ : Finset (Family U)).card := by
    rw [card_univ]
    suffices ((F.card:ℝ) < T) by exact_mod_cast this
    calc
      _ ≤ (↑(∑ i ∈ range (n/2), (failed U (i+1)).card):ℝ) := by exact_mod_cast card_biUnion_le
      _ = ∑ i ∈ range (n/2), ((failed U (i+1)).card:ℝ) := by rw [Nat.cast_sum]
      _ ≤ ∑ i ∈ range (n/2), (T:ℝ)*(1/2:ℝ)^(i+1) := by
        refine sum_le_sum fun i hi => failed_bound ?_ ?_ <;>
          have hh := mem_range.mp hi <;> unfold n at hh <;> omega
      _ < T := by
        rw [← mul_sum]
        simpa using mul_lt_mul_of_pos_left (geom_half (n/2)) hT
  obtain ⟨P,_,hp⟩ := exists_mem_notMem_of_card_lt_card hF
  refine ⟨P,fun S hs => ?_⟩
  by_cases he : S.card = 0
  · exact ⟨0,by omega⟩
  by_contra! h
  apply hp
  refine mem_biUnion.mpr ⟨S.card-1,mem_range.mpr (by unfold n;omega),
    mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,by omega⟩,?_⟩⟩
  exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _,(h i).le⟩

end QGCT.Quantum.Scatter
