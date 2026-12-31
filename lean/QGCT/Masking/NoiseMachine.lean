module

public import QGCT.Masking.NoiseOrbitScale

/-!
# Translation states and coordinate updates

A state consists of a fixed list of translated bits including the
current point. Each coordinate flip has a proposed Boolean update of
those bits. A wrong update need not invalidate the whole construction.
We count separately the starting points where each update fails.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.Moments
open Cslib.Circuits.Boolean (interpretation)

namespace Noise

structure Machine (n s : ℕ) where
  probe : Fin s → BitString n
  out : Fin s
  atZero : probe out = origin n
  update : Fin n → Fin s → BooleanFunction s

namespace Machine

variable {n s B : ℕ} (C : Machine n s) (f : BooleanFunction n)

def state (a : BitString n) : BitString s := fun j => f (shift a (C.probe j))

@[simp] theorem output (a : BitString n) : C.state f a C.out = f a := by
  simp [state,C.atZero]

def step (i : Fin n) (u : BitString s) : BitString s := fun j => C.update i j u

def errorSet (i : Fin n) : Finset (BitString n) :=
  univ.filter fun a => C.state f (shift (oneBit i) a) ≠ C.step i (C.state f a)

def mistakes (S : Finset (Fin n)) := ∑ i ∈ S, #(C.errorSet f i)

def Cheap (B : ℕ) : Prop := ∀ i j, size (C.update i j) ≤ B

def advance (i : Fin n) (z : BitString n → BitString s)
    (x : BitString n) : BitString s := if x i then C.step i (z x) else z x

def wires (z : BitString n → BitString s) := Set.range (fun j x => z x j)

theorem synthesize_update (h : C.Cheap B) (i : Fin n) (j : Fin s)
    (z : BitString n → BitString s) :
    Synthesis interpretation (inputs n ∪ wires z) {fun x => C.step i (z x) j} B := by
  obtain ⟨c,hc,hs⟩ := exists_computes_size_eq_complexity (I := interpretation)
    (f := single (C.update i j))
  let u := fun j x => z x j
  have hu (k : Fin s) : u k ∈ inputs n ∪ wires z := Set.mem_union_right _ ⟨k,rfl⟩
  apply (Synthesis.circuit (I := interpretation) c u hu).mono .rfl _ (hs.trans_le (h i j))
  exact Set.singleton_subset_iff.mpr ⟨0,funext fun x => congrFun (hc (z x)) 0⟩

theorem synthesize_step (h : C.Cheap B) (i : Fin n) (z : BitString n → BitString s) :
    Synthesis interpretation (inputs n ∪ wires z) (wires (C.advance i z)) (s * (B+4)) := by
  have he (j : Fin s) :
      Synthesis interpretation (inputs n ∪ wires z) {fun x => C.advance i z x j} (B+4) := by
    have hx : (fun x : BitString n => x i) ∈ inputs n ∪ wires z :=
      Set.mem_union_left _ ⟨i,rfl⟩
    have hz : (fun x => z x j) ∈ inputs n ∪ wires z := Set.mem_union_right _ ⟨j,rfl⟩
    have hh := ((Synthesis.of_mem hx).and (C.synthesize_update h i j z)).or
      ((Synthesis.of_mem hx).not.and (Synthesis.of_mem hz))
    have hu : (fun x => x i && C.step i (z x) j || (! x i) && z x j) =
        (fun x => C.advance i z x j) := by
      funext x
      cases ht : x i <;> simp [advance,ht]
    rw [hu] at hh
    exact hh.mono .rfl .rfl (by omega)
  simpa [wires] using (Synthesis.family (fun j x => C.advance i z x j) (fun _ => B+4) he)

end Machine

end Noise

end QGCT.Masking
