module

public import QGCT.Uniform.Blind
public import QGCT.Uniform.Computable
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# The operator algebra of finite propagation in word length

Products compose length bounds in either direction. The norm closure
of the union of the resulting spaces contains time evolutions given by
exponentials, even though the exponential need not have finite propagation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Encoding Turing.MultiTapeTM Filter Metric
open scoped Classical

namespace QGCT.Uniform.Cone

structure Bound where
  g : ℕ → ℕ
  mono : Monotone g
  grow : ∀ n, n ≤ g n
  effective : IsComputable g encUnary encUnary

theorem middle {V W : Operator} {x y : Word} (h : (V*W) (ket x) y ≠ 0) :
    ∃ z, W (ket x) z ≠ 0 ∧ V (ket z) y ≠ 0 := by
  by_contra! hh
  let u := W (ket x)
  let φ := (lp.evalCLM ℂ (fun _ : Word => ℂ) 2 y).comp V
  have hs := (lp.hasSum_single (by norm_num) u).mapL φ
  have hz (z : Word) : φ (lp.single 2 z (u z)) = 0 := by
    by_cases hu : u z = 0
    · simp [hu]
    have he : (lp.single 2 z (u z) : Hilbert) = u z • ket z := by
      simp [ket,← lp.single_smul]
    rw [he,map_smul,show φ (ket z) = 0 from hh z hu,smul_zero]
  apply h
  change φ u = 0
  simpa [hz] using hs.tsum_eq.symm

namespace Bound

variable (B : Bound) {V W : Operator} {m n : ℕ}

def steps (k : ℕ) (T : Operator) := Supported (B.g^[k]) T

theorem length_mono (x k : ℕ) : x ≤ B.g^[k] x :=
  B.mono.monotone_iterate_of_le_map (B.grow x) (Nat.zero_le k)

theorem steps_iff : B.steps n V ↔
    ∀ x y, V (ket x) y ≠ 0 →
      y.length ≤ B.g^[n] x.length ∧ x.length ≤ B.g^[n] y.length := by
  constructor
  · intro h x y he
    constructor
    · exact le_of_not_gt (fun hl => he (h _ _ (.inl ⟨(B.length_mono _ _).trans_lt hl,hl⟩)))
    exact le_of_not_gt (fun hl => he (h _ _ (.inr ⟨(B.length_mono _ _).trans_lt hl,hl⟩)))
  intro h x y hf
  by_contra he
  exact hf.elim (fun h' => (h _ _ he).1.not_gt h'.2) (fun h' => (h _ _ he).2.not_gt h'.2)

theorem steps_weaken (h : B.steps n V) (hle : n ≤ m) : B.steps m V := by
  rw [B.steps_iff] at *
  intro x y he
  obtain ⟨h₁,h₂⟩ := h x y he
  exact ⟨h₁.trans (B.mono.monotone_iterate_of_le_map (B.grow _) hle),
    h₂.trans (B.mono.monotone_iterate_of_le_map (B.grow _) hle)⟩

theorem steps_mul (h : B.steps m V) (k : B.steps n W) : B.steps (m+n) (V*W) := by
  rw [B.steps_iff] at h k ⊢
  intro x y he
  obtain ⟨z,hx,hy⟩ := middle he
  obtain ⟨h₁,h₂⟩ := h z y hy
  obtain ⟨k₁,k₂⟩ := k x z hx
  constructor
  · rw [Function.iterate_add_apply]
    exact h₁.trans (B.mono.iterate m k₁)
  rw [Nat.add_comm,Function.iterate_add_apply]
  exact k₂.trans (B.mono.iterate n h₂)

theorem steps_add (h : B.steps n V) (k : B.steps n W) : B.steps n (V+W) := by
  intro x y hf
  change V (ket x) y + W (ket x) y = 0
  rw [h _ _ hf,k _ _ hf,zero_add]

theorem scalar (c : ℂ) : B.steps 0 (algebraMap ℂ Operator c) := by
  intro x y h
  have hn : y ≠ x := by
    rintro rfl
    simp [Far] at h
  change c * ket x y = 0
  simp [ket,lp.single_apply,hn]

def finite : Subalgebra ℂ Operator where
  carrier := {T | ∃ k, B.steps k T}
  zero_mem' := ⟨0,fun _ _ _ => rfl⟩
  one_mem' := ⟨0,by simpa using B.scalar 1⟩
  add_mem' := by
    rintro V W ⟨m,h⟩ ⟨n,k⟩
    exact ⟨max m n,B.steps_add (B.steps_weaken h (le_max_left _ _))
      (B.steps_weaken k (le_max_right _ _))⟩
  mul_mem' := by
    rintro V W ⟨m,h⟩ ⟨n,k⟩
    exact ⟨m+n,B.steps_mul h k⟩
  algebraMap_mem' c := ⟨0,B.scalar c⟩

def dynamics := B.finite.topologicalClosure

theorem local_mem (h : Supported B.g V) : V ∈ B.dynamics :=
  B.finite.le_topologicalClosure (show V ∈ B.finite from ⟨1,by simpa [steps] using h⟩)

theorem exp_mem (h : V ∈ B.dynamics) (z : ℂ) : NormedSpace.exp (z • V) ∈ B.dynamics :=
  NormedSpace.exp_mem (R := ℂ) (s := B.dynamics) B.finite.isClosed_topologicalClosure
    (B.dynamics.smul_mem h z)

end Bound
end QGCT.Uniform.Cone
