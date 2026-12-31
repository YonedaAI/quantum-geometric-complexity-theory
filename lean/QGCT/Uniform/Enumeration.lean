module

public import QGCT.Uniform.Metric
public import QGCT.Uniform.Blind
import Mathlib.Data.Set.Finite.List

/-!
# There is no computable list of sufficient quiet swaps

Only uniform computability on unary words is needed for this
obstruction. One infinite P set is eventually avoided by each
matching in the list, so every subset passes all their tests.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Encoding Filter
open scoped Classical

namespace QGCT.Uniform.Quiet

def total (F : ℕ × ℕ → ℕ) (n k : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i v => v + F (i,n)) k

theorem total_le (F : ℕ × ℕ → ℕ) (n i k : ℕ) (h : i < k) : F (i,n) ≤ total F n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    change F (i,n) ≤ total F n k + F (k,n)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hl|rfl
    · exact (ih hl).trans (Nat.le_add_right _ _)
    exact Nat.le_add_left _ _

theorem total_effective (F : ℕ × ℕ → ℕ) (h : Computable F) :
    Computable (fun n => total F n (n+1)) := by
  have hs : Computable₂ (fun (n : ℕ) (s : ℕ × ℕ) => s.2 + F (s.1,n)) :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (h.comp ((Computable.fst.comp Computable.snd).pair Computable.fst))).to₂
  exact Computable.nat_rec (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 1))
    (Computable.const 0) hs

variable (D : ℕ → Quiet)

def UniformLengths := Computable (fun p : ℕ × ℕ =>
  (swap (D p.1).pair (encUnary p.2)).length)

theorem unary_lengths {u : ℕ × Word → Word} (h : Computable u) :
    Computable (fun p : ℕ × ℕ => (u (p.1,encUnary p.2)).length) := by
  have hp : Computable (fun p : ℕ × ℕ => (p.1, encUnary p.2)) :=
    Computable.fst.pair (computable_encUnary.comp Computable.snd)
  exact Primrec.list_length.to_comp.comp (h.comp hp)

theorem lengths_of_computable
    (h : Computable (fun p : ℕ × Word => swap (D p.1).pair p.2)) : UniformLengths D :=
  unary_lengths h

theorem missed (h : UniformLengths D) :
    ∃ Q ∈ P encBits, Q.Infinite ∧
      ∀ i, ∀ᶠ j in atTop, ∀ b, (D i).pair (j,b) ∉ Q := by
  let F := fun p : ℕ × ℕ => (swap (D p.1).pair (encUnary p.2)).length
  let g := fun n => total F n (n+1)
  obtain ⟨Q,hq,hi,hu,hf⟩ := Cone.escape_unary (unary_iff.mpr (total_effective F h))
  refine ⟨Q,hq,hi,fun i => ?_⟩
  let e := (D i).pair
  have ht (b : Bool) : ∀ᶠ j in atTop, i < (e (j,b)).length := by
    filter_upwards [(port_infinity e b).eventually
      (List.finite_length_le Bool i).compl_mem_cofinite] with j hj
    exact lt_of_not_ge hj
  filter_upwards [ht false,ht true,(D i).quiet _ hq] with j h₁ h₂ he
  have hh (b : Bool) (hx : e (j,b) ∈ Q) (hl : i < (e (j,b)).length) :
      (e (j,!b)).length ≤ g (e (j,b)).length := by
    have hp : F (i,(e (j,b)).length) ≤ g (e (j,b)).length :=
      total_le F _ i _ (Nat.lt_succ_of_lt hl)
    change (swap e (encUnary (e (j,b)).length)).length ≤ _ at hp
    rwa [← hu _ hx,swap_apply] at hp
  have hn : e (j,false) ∉ Q := by
    intro hx
    have hy := he.mp hx
    have ne : e (j,false) ≠ e (j,true) := fun h' => Bool.false_ne_true (Prod.mk.inj (e.injective h')).2
    rcases hf _ hx _ hy ne with h'|h'
    · exact (hh _ hx h₁).not_gt h'.2
    exact (hh _ hy h₂).not_gt h'.2
  rintro (_|_)
  · exact hn
  exact mt he.mpr hn

theorem blind (h : UniformLengths D) :
    ∃ A ∈ E encBits, A ∉ P encBits ∧
      ∀ i, IsCompactOperator ((detect A).commutator (D i).pair) := by
  obtain ⟨Q,hq,hi,hm⟩ := missed D h
  obtain ⟨A,ha,he,hp⟩ := Cone.hard_in_E hq hi
  refine ⟨A,he,hp,fun i => (compact_iff _).mpr (le_antisymm ?_ (essential_nonneg _))⟩
  apply (detect A).essential_le_of_pairs _ le_rfl
  filter_upwards [hm i] with j hj
  simp [detect_value,mt (@ha _) (hj false),mt (@ha _) (hj true)]

theorem not_surjective (h : UniformLengths D) : ¬ Function.Surjective D := by
  obtain ⟨A,he,hp,hq⟩ := blind D h
  obtain ⟨S,hs⟩ := (criterion (isDecidable_of_mem_EXP (E_subset_EXP he))).mp hp
  intro hf
  obtain ⟨i,rfl⟩ := hf S
  exact zero_ne_one (((compact_iff _).mp (hq i)).symm.trans ((D i).unit_of_oriented hs))

end QGCT.Uniform.Quiet
