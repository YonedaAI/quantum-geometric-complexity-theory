module

public import QGCT.Quantum.PairedBatch

/-!
# Distinct off-diagonal partners for every nondoubled omitted stem
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Paired

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Scope
open QGCT.Quantum.Localize QGCT.Quantum.Frontier
open QGCT.Quantum.Tripod (Preset Redundant)

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
    {A : Finset (Gain C (arcInputs m))} {g h : Fin C.size} {i j : Fin (m*m)}
    {T S W L : Finset (Fin (m*m))} {H : Finset (Fin C.size)}
    {x y z : BitString (m*m)} {M : Assignment A}

open scoped Classical

open QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.PinCut (handled)

variable (f : Rigid A) (hm : 30 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))

structure Sharing (A : Finset (Gain C (arcInputs m))) extends Channels C (handled A) where
  mate : Fin (m*m) → Fin C.size
  after : Fin (m*m) → Fin C.size
  selected_key : ∀ i ∈ handled A, key i ∈ selected A
  quiet : ∀ i ∈ handled A, Eligible A i (signal i)
  alternate : ∀ i ∈ handled A, share i ≠ mate i ∧ Reads C (key i) (mate i)
  next : ∀ i ∈ handled A, after i ∈ Reclaim.room A ∧ Feeds C (share i) (after i)

include f hm hc

theorem sharing : Nonempty (Sharing A) := by
  have hA : 1 < (arcInputs m).card := by
    rw [card_arcInputs]
    exact lt_of_lt_of_le (by decide : 1 < 4*3) (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨o,_⟩ := Unbranched.output_gate hc (hamiltonian_resilient (by omega)) hA
  let : Nonempty (Fin C.size) := ⟨o⟩
  let : Nonempty (Fin (m*m)) := ⟨⟨0,Nat.mul_pos (by omega) (by omega)⟩⟩
  have hi {i} (hi : i ∈ handled A) : i ∈ omitted A := (mem_filter.mp hi).1
  have si {i} (hi : i ∈ handled A) : Stem A i := (mem_filter.mp hi).2.1
  choose! u hu d ed eu using fun i (hi : i ∈ handled A) => PinCut.shared hi
  have nd (i) (h : i ∈ handled A) : d i ∈ directSet A :=
    mem_first.mpr ⟨_,hu _ h,eu _ h⟩
  have ne (i) (h : i ∈ handled A) : u i ∉ handled A :=
    fun e => (info (hi e)).2.1 (hu _ h)
  have hn (i) (h : i ∈ handled A) : Shared C (u i) i :=
    ⟨(ne_of_mem_of_not_mem h (ne i h)).symm,d i,eu _ h,ed _ h⟩
  have inj : Set.InjOn u ↑(handled A) := fun i hi j hj e =>
    one_neighbor hc (hamiltonian_resilient (by omega)) f.toFrame
      (retained (hu _ hi)) (hn _ hi) (e.symm ▸ hn _ hj)
  choose! p ap np using fun i (h : i ∈ handled A) => extra_stem hc
    (hamiltonian_resilient (by omega)) f (si h) (info (hi h)).2.1
  have ep (i) (h : i ∈ handled A) : Eligible A i (p i) :=
    ⟨ap i h,np i h,Or.inl (si h)⟩
  have ip : Set.InjOn p ↑(handled A) := fun i a j b e =>
    Reclaim.unique hm hc (hi a) (hi b) (ep i a) (e.symm ▸ ep j b)
  choose! q eq using fun i (h : i ∈ handled A) => (retained (hu _ h)).other (d i)
  choose! v hv ev using fun i (h : i ∈ handled A) =>
    Reclaim.forward f (d i) (mem_union_left _ (nd _ h))
  refine ⟨⟨⟨u,d,p,fun _ h => (info (hi h)).1,fun i h => (retained (hu _ h)).mem,
    ne,inj,ip,?_,?_,?_⟩,q,v,hu,ep,eq,fun i h => ⟨hv i h,ev i h⟩⟩⟩
  · exact fun i h => ⟨eu i h,((si h).open1 (ed i h)).binary⟩
  · exact fun i h => ⟨(ap i h).reads,((si h).open1 (ap i h).reads).binary⟩
  exact fun i h _ e => ((ap i h).pair (ed i h)
    (ne_of_mem_of_not_mem (nd i h) (np i h)).symm e).symm

end QGCT.Quantum.Paired
