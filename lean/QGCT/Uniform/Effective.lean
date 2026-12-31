module

public import QGCT.Uniform.Disjoint
public import QGCT.Uniform.Approximation

/-!
# The effective family of quiet swaps

Each permutation in the family is computable. For every decidable
language, membership in P is equivalent to compact commutation with
each member. A negative instance has a single computable witness
with unit disagreement on every active pair.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Encoding Filter
open scoped Classical

namespace QGCT.Uniform.Quiet

variable (D : Quiet)

def lookup (x : Word) (n : ℕ) :=
  Nat.rec (motive := fun _ => Word) x (fun j last =>
    bif decide (x = D.pair (j,false)) then D.pair (j,true)
    else bif decide (x = D.pair (j,true)) then D.pair (j,false) else last) n

theorem lookup_correct (x : Word) (n : ℕ) : D.lookup x n =
    if ∃ j < n, ∃ b, x = D.pair (j,b) then swap D.pair x else x := by
  induction n with
  | zero => simp [lookup]
  | succ n ih =>
    have he : D.lookup x (n+1) =
        (bif decide (x = D.pair (n,false)) then D.pair (n,true)
        else bif decide (x = D.pair (n,true)) then D.pair (n,false) else D.lookup x n) := rfl
    rw [he]
    by_cases h₀ : x = D.pair (n,false)
    · rw [ite_eq_left ⟨n,by omega,false,h₀⟩,h₀]
      simp
    by_cases h₁ : x = D.pair (n,true)
    · rw [ite_eq_left ⟨n,by omega,true,h₁⟩]
      simp [h₁]
    have hf : (∃ j < n+1, ∃ b, x = D.pair (j,b)) ↔ ∃ j < n, ∃ b, x = D.pair (j,b) := by
      constructor
      · rintro ⟨j,hj,b,hb⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl|rfl
        · exact ⟨_,hl,_,hb⟩
        cases b <;> contradiction
      rintro ⟨j,hj,h⟩
      exact ⟨j,by omega,h⟩
    simp only [hf]
    simp [h₀,h₁,ih]

theorem lookup_total (x : Word) : D.lookup x (Encodable.encode x) = swap D.pair x := by
  rw [lookup_correct]
  split
  · rfl
  next h =>
    symm
    apply swap_fixed
    rintro ⟨⟨n,b⟩,rfl⟩
    exact h ⟨_,D.bound n b,b,rfl⟩

theorem computable_swap : Computable (swap D.pair) := by
  let m := fun s : Word × (ℕ × Word) => s.2.1
  have hc : Computable m := Computable.fst.comp Computable.snd
  have hl := D.left.comp hc
  have hr := D.right.comp hc
  have ho := (ComputablePred.eq Computable.fst hl).decide.cond hr
    ((ComputablePred.eq Computable.fst hr).decide.cond hl (Computable.snd.comp Computable.snd))
  exact (Computable.nat_rec Computable.encode Computable.id ho.to₂).of_eq D.lookup_total

theorem machine : IsComputable (swap D.pair) encBits encBits :=
  isComputable_of_computable_enc _ D.computable_swap (fun _ => rfl)

theorem compact {A : Set Word} (ha : A ∈ P encBits) :
    IsCompactOperator ((detect A).commutator D.pair) := by
  classical
  refine finite_rows_compact _ ?_
  have h := (swap_cofinite_iff D.pair (P := (· ∈ A))).mpr (D.quiet A ha)
  filter_upwards [h] with x hx
  intro v
  rw [Reading.at_word]
  simp [detect_value,hx]

theorem unit_of_oriented {A : Set Word} (ha : ∀ n, oriented D.pair A n) :
    essential ((detect A).commutator D.pair) = 1 := by
  refine le_antisymm ((essential_le_norm _).trans (Reading.commutator_norm _ _))
    (le_of_not_gt fun h => ?_)
  obtain ⟨n,hn⟩ := ((detect A).pairs_of_essential_lt D.pair h).exists
  simp [detect_value,(ha n).1,(ha n).2] at hn

theorem criterion {A : Set Word} (ha : IsDecidable A encBits) :
    A ∉ P encBits ↔ ∃ S : Quiet, ∀ n, oriented S.pair A n := by
  refine ⟨fun h => quiet_witness ha ha.compl disjoint_compl_right (mt cuts_compl.mp h),?_⟩
  rintro ⟨S,hs⟩ h
  exact zero_ne_one (((compact_iff _).mp (S.compact h)).symm.trans (S.unit_of_oriented hs))

theorem separation :
    P encBits ≠ NP encBits ↔
    ∃ (D : Description) (S : Quiet), ∀ n, oriented S.pair D.language n := by
  obtain ⟨U⟩ := exists_universal
  rw [U.separation_iff]
  exact exists_congr fun D => (U.split_iff (Universal.decidable_np D.in_NP)).symm.trans
    (criterion (Universal.decidable_np D.in_NP))

end QGCT.Uniform.Quiet
