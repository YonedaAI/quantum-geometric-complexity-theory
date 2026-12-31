module

public import QGCT.TensorPricing.GraphCost

/-!
# Successive spaces of partial rows of a Boolean tensor

Across a cut with m bits still to read, the state space is the span
of the current rows. Fixing the next bit maps it to the next row space.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset
open scoped Classical

namespace QGCT.Cycles

namespace Line
open QGCT.TensorPricing

variable {n m k : ℕ} {K : Type*} [Field K] {F : List Bool → K}

abbrev Config (m : ℕ) := Fin m → Bool

def slice (F : List Bool → K) (k m : ℕ) : Matrix (Config k) (Config m) K :=
  Matrix.of fun x y => F (List.ofFn x ++ List.ofFn y)

def width (F : List Bool → K) (n m : ℕ) := max 1 (slice F (n-m) m).rank

theorem width_pos (F : List Bool → K) (n m : ℕ) : 0 < width F n m := by
  unfold width
  omega

def space (F : List Bool → K) (n m : ℕ) :=
  Submodule.span K (Set.range (slice F (n-m) m).row)

theorem read_step (hm : m < n) (b : Bool) {f : Config (m+1) → K}
    (h : f ∈ space F n (m+1)) :
    (fun y : Config m => f (Fin.cons b y)) ∈ space F n m := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u,rfl⟩ := hf
    apply Submodule.subset_span
    have hh : (List.ofFn u ++ [b]).length = n-m := by simp;omega
    have hs : ∃ v : Config (n-m), List.ofFn v = List.ofFn u ++ [b] := by
      generalize he : List.ofFn u ++ [b] = w at *
      rw [← hh]
      exact ⟨_,List.ofFn_get _⟩
    obtain ⟨v,hv⟩ := hs
    refine ⟨v,funext fun y => ?_⟩
    change F (List.ofFn v ++ List.ofFn y) =
      F (List.ofFn u ++ List.ofFn (Fin.cons b y))
    rw [hv,List.append_assoc,List.ofFn_succ]
    simp
  | zero => exact (space F n m).zero_mem
  | add _ _ _ _ h₁ h₂ => exact (space F n m).add_mem h₁ h₂
  | smul c _ _ h => exact (space F n m).smul_mem c h

structure Frame (F : List Bool → K) (n m : ℕ) where
  row : Fin (width F n m) → Config m → K
  internal : ∀ i, row i ∈ space F n m
  span : ∀ g ∈ space F n m, ∃ c : Fin (width F n m) → K,
    ∀ x, g x = ∑ i, c i * row i x

theorem has_frame (F : List Bool → K) (n m : ℕ) : Nonempty (Frame F n m) := by
  let S := space F n m
  have he : (slice F (n-m) m).rank = Module.finrank K S := (finrank_span_range_row _).symm
  by_cases h : Module.finrank K S = 0
  · have : Subsingleton S := Module.finrank_zero_iff.mp h
    refine ⟨fun _ _ => 0,fun _ => S.zero_mem,fun g hg => ⟨fun _ => 0,fun x => ?_⟩⟩
    have hx : g = 0 := congrArg Subtype.val (Subsingleton.elim (⟨g,hg⟩ : S) 0)
    simp [hx]
  have hw : Module.finrank K S = width F n m := by unfold width;omega
  let B := Module.finBasisOfFinrankEq K S hw
  refine ⟨fun i => (B i).val,fun i => (B i).property,fun g hg => ?_⟩
  let u : S := ⟨g,hg⟩
  refine ⟨fun i => B.repr u i,fun x => ?_⟩
  have hh := congrArg (fun v : S => v.val x) (B.sum_repr u)
  simpa only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,u] using hh.symm

def frame (F : List Bool → K) (n m : ℕ) := Classical.choice (has_frame F n m)

theorem start (F : List Bool → K) (n : ℕ) :
    ∃ A : Fin (width F n n) → K, ∀ x, F (List.ofFn x) =
      ∑ i, A i * (frame F n n).row i x := by
  apply (frame F n n).span
  apply Submodule.subset_span
  refine ⟨fun _ => false,funext fun x => ?_⟩
  change F (List.ofFn (fun _ : Fin (n-n) => false) ++ List.ofFn x) = _
  simp

theorem advance (F : List Bool → K) (n m : ℕ) (b : Bool) (i : Fin (width F n (m+1))) :
    ∃ T : Fin (width F n m) → K, m < n → ∀ x,
      (frame F n (m+1)).row i (Fin.cons b x) = ∑ j, T j * (frame F n m).row j x := by
  by_cases hm : m < n
  · obtain ⟨T,hT⟩ := (frame F n m).span _ (read_step hm b ((frame F n (m+1)).internal i))
    exact ⟨T,fun _ => hT⟩
  exact ⟨fun _ => 0,fun he => (hm he).elim⟩


end Line

end QGCT.Cycles
