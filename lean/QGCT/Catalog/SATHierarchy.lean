module

public import QGCT.Catalog.SATFamilies
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Polynomial
public import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime

/-!
# No fixed deterministic polynomial degree suffices for the surviving candidates

Use CSLib's deterministic polynomial time hierarchy on the payload.
Each degree d has a fixed clocked polynomial-time candidate outside
DTIME(n^d), passing the whole unit exam and any specified finite
enlargement while missing infinitely many true SAT instances.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

namespace Tag

variable {r : ℕ} {A E : Set (List Bool)}

open _root_.Turing Filter

theorem uniform_reduction {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) (d : ℕ) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ B ∈ DTIME encBits (· ^ d),
      f ⁻¹' B ∈ DTIME encBits (· ^ e) := by
  obtain ⟨t,s,ht,hs,h⟩ := hf
  have hcost : ComputableInOWithOutput f encBits encBits
      (fun x => t (encBits x).length) (fun x => t (encBits x).length + s (encBits x).length) :=
    .of_bounds h 1 (fun _ => by omega) (fun _ => by omega) (fun x => by
      have := h.length_le x
      omega)
  let u (n : ℕ) := t n + t n ^ d
  have hu : PolynomiallyBounded u := by unfold u; fun_prop
  obtain ⟨e,he⟩ := hu
  refine ⟨e+1,Nat.succ_pos _,fun B hB => ?_⟩
  have hle : ∀ᶠ n in atTop, u n ≤ n^(e+1) := by
    filter_upwards [he,eventually_ge_atTop 1] with n hn hp
    exact hn.trans (Nat.pow_le_pow_right hp (Nat.le_succ _))
  apply DTIME_mono_of_eventually_le hle
  refine preimage_mem_DTIME (C := 1) hB hcost ?_
  intro x
  rw [one_mul]
  exact Nat.le_succ_of_le (Nat.add_le_add_left (Nat.pow_le_pow_left (h.length_le x) d) _)

theorem payload_hard (r d : ℕ) (hE : E.Finite) (he : ∀ x ∈ E, List.length x ≤ r) :
    ∃ A : Set (List Bool), family r E A ∈ P encBits ∧
      family r E A ∉ DTIME encBits (· ^ d) := by
  obtain ⟨e,he',ht⟩ := uniform_reduction (embed_poly r) d
  have hh := DTIME_pow_ssubset_DTIME_pow he' (Nat.lt_succ_self e)
  obtain ⟨A,hA,hn⟩ := Set.exists_of_ssubset hh
  refine ⟨A,family_poly r hE (mem_P_iff_exists_mem_DTIME.mpr ⟨_,hA⟩),?_⟩
  intro h
  have hu := ht _ h
  rw [read_family he] at hu
  exact hn hu

theorem hierarchy (d : ℕ) (hE : E.Finite) :
    ∃ i, Uniform.Search.base i ∉ DTIME encBits (· ^ d) ∧
      Uniform.Search.base i ⊆ sat.language ∧
      ((sat.language : Set (List Bool)) \ Uniform.Search.base i).Infinite ∧
      (∀ x : List Bool, Singletons (cnfDecoder.decode x) ∨ x ∈ E →
        (x ∈ Uniform.Search.base i ↔ x ∈ sat.language)) ∧
      ∀ u p, Table (Uniform.Search.base i) u p := by
  obtain ⟨r,he⟩ := cover_length hE
  obtain ⟨A,hA,hn⟩ := payload_hard r d hE he
  obtain ⟨i,hi⟩ := Uniform.Search.exhaustive hA
  refine ⟨i,?_⟩
  rw [hi]
  exact ⟨hn,family_sound _ _ _,family_misses _ _ hE,
    fun _ h => family_complete h,family_table _ _ _⟩

end Tag

end QGCT.Catalog.Split
