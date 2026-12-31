module

public import QGCT.Quantum.BriefSupport

/-!
# Three steps to a common gate

Two readers each have a sole exit. Both exits in turn lead only to the
same final gate. Removing that gate leaves dependency only inside the
two arms, so the input is short up to the final gate.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Cone QGCT.Quantum.Cone.Dominator QGCT.Quantum.Surplus

namespace QGCT.Quantum.Brief

open QGCT.BooleanSemantics

variable {n m d : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {g h k : Fin C.size} {w : Wire n C.size} {i j : Fin n}

variable {r p : Fin C.size}

structure Fork (C : Circuit signature n 1) (i : Fin n) (g r h p k : Fin C.size) : Prop where
  first : Wire.input i ∈ args C g
  second : Wire.input i ∈ args C r
  cover : ∀ t, Wire.input i ∈ args C t → t = g ∨ t = r
  left : Wire.gate g ∈ args C h
  right : Wire.gate r ∈ args C p
  endLeft : Wire.gate h ∈ args C k
  nextG : Sole C g h
  nextR : Sole C r p
  nextH : Sole C h k
  nextP : Sole C p k
  out : C.outputs 0 ≠ .input i ∧ C.outputs 0 ≠ .gate g ∧ C.outputs 0 ≠ .gate r ∧
    C.outputs 0 ≠ .gate h ∧ C.outputs 0 ≠ .gate p

namespace Fork

variable (f : Fork C i g r h p k)
include f

lemma residual_cases (hw : i ∈ Dominator.residual C (.gate k) w) :
    w = .input i ∨ w = .gate g ∨ w = .gate r ∨ w = .gate h ∨ w = .gate p := by
  induction w using C.program.wire_induction with
  | input j =>
    simp only [Dominator.residual,reduceCtorEq,ite_false,mem_singleton] at hw
    exact Or.inl (congrArg _ hw.symm)
  | gate t ih =>
    rw [Dominator.residual] at hw
    split at hw
    · exact (notMem_empty _ hw).elim
    rename_i ht
    obtain ⟨a,ha,hs⟩ := mem_biUnion.mp hw
    have eh : (C.program.lines t).wires a ∈ args C t := mem_image_of_mem _ ha
    rcases ih a hs with e | e | e | e | e <;> rw [e] at eh
    · rcases f.cover t eh with rfl | rfl <;> simp
    · simp [f.nextG _ eh]
    · simp [f.nextR _ eh]
    · exact (ht (congrArg _ (f.nextH _ eh))).elim
    exact (ht (congrArg _ (f.nextP _ eh))).elim

lemma dominates : Dominates C (.gate k) i := by
  intro hi
  have := f.residual_cases hi
  exact (by have := f.out; tauto)

lemma close : Close C i k 3 := by
  intro t ht h
  have one (d : ℕ) (u : Fin C.size) (e : Wire.input i ∈ args C u) :
      i ∈ nearby C (d+1) (.gate u) :=
    mem_biUnion.mpr ⟨_,e,by simp [nearby]⟩
  have two (d : ℕ) (u v : Fin C.size) (e : Wire.input i ∈ args C u)
      (e' : Wire.gate u ∈ args C v) : i ∈ nearby C (d+2) (.gate v) :=
    mem_biUnion.mpr ⟨_,e',one d _ e⟩
  by_cases he : t = k
  · subst t
    exact mem_biUnion.mpr ⟨_,f.endLeft,two 0 _ _ f.first f.left⟩
  have hr : i ∈ Dominator.residual C (.gate k) (.gate t) := by
    by_contra hn
    rcases (lost C _ _ _ h hn).2 with hs | hs
    · exact he (Wire.gate.inj hs)
    exact (not_lt_of_ge (Nat.succ_le_succ ht)) hs
  have hs := f.residual_cases hr
  simp only [reduceCtorEq,Wire.gate.injEq,false_or] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact one 2 _ f.first
  · exact one 2 _ f.second
  · exact two 1 _ _ f.first f.left
  exact two 1 _ _ f.second f.right

end Fork

end QGCT.Quantum.Brief
