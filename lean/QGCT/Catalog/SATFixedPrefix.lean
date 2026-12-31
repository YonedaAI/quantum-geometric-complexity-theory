module

public import QGCT.Catalog.SATFixed

/-!
# Finite prefix search for globally resource-bounded languages

An arbitrarily large finite truth table fits some constant-time
prefix tree. A bounded collection of fixed indices can fit unbounded
prefixes only when one index gives an exact implementation.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing

namespace UniformCost

variable {L A : Set (List Bool)} {ρ σ : ℕ → ℕ}

open Uniform.Search (base)
open Finset

def truncate (L : Set (List Bool)) (m : ℕ) : Set (List Bool) :=
  {x | x.take (m+1) ∈ L}

theorem truncated (L : Set (List Bool)) (m : ℕ) (ρ : ℕ → ℕ) :
    Fixed (truncate L m) ρ := by
  let C := costBits 0 (Lookup.Node m) (m+1) 0 * (m+1)
  refine ⟨0,Lookup.Node m,inferInstance,Lookup.tree L m,fun _ => m+1,fun _ => 0,C,?_,
    fun n => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩
  intro n x _
  have he : MultiTapeTM.indicator (truncate L m) x =
      MultiTapeTM.indicator L (x.take (m+1)) := by
        by_cases h : x.take (m+1) ∈ L <;> simp [MultiTapeTM.indicator,truncate,h]
  rw [he]
  exact (Lookup.local_run L x m).mono (Nat.succ_le_succ (min_le_left _ _)) le_rfl

theorem truncated_P (L : Set (List Bool)) (m : ℕ) :
    truncate L m ∈ P encBits :=
  polynomial.mpr ⟨0,truncated _ _ _⟩

def Hits (L : Set (List Bool)) (ρ : ℕ → ℕ) (c m : ℕ) :=
  ∃ i : Fin c, Fixed (base i.val) ρ ∧
    ∀ x : List Bool, x.length ≤ m → (x ∈ base i.val ↔ x ∈ L)

theorem hits_finite (L : Set (List Bool)) (ρ : ℕ → ℕ) (m : ℕ) : ∃ c, Hits L ρ c m := by
  obtain ⟨i,hi⟩ := Uniform.Search.exhaustive (truncated_P L m)
  refine ⟨i+1,⟨i,Nat.lt_succ_self _⟩,?_⟩
  change Fixed (base i) ρ ∧ ∀ x : List Bool, x.length ≤ m → (x ∈ base i ↔ x ∈ L)
  rw [hi]
  exact ⟨truncated L m ρ,fun x hx => by simp [truncate,List.take_of_length_le
    (by omega : x.length ≤ m+1)]⟩

def least (L : Set (List Bool)) (ρ : ℕ → ℕ) (m : ℕ) :=
  Nat.find (hits_finite L ρ m)

theorem least_le {c : ℕ} : least L ρ m ≤ c ↔ Hits L ρ c m := by
  refine ⟨fun hc => ?_,Nat.find_min' (hits_finite L ρ m)⟩
  obtain ⟨i,hi⟩ := Nat.find_spec (hits_finite L ρ m)
  exact ⟨i.castLE hc,hi⟩

theorem least_mono (L : Set (List Bool)) (ρ : ℕ → ℕ) : Monotone (least L ρ) := by
  intro a z haz
  obtain ⟨i,hi,h⟩ := least_le.mp (le_refl (least L ρ z))
  exact least_le.mpr ⟨i,hi,fun x hx => h x (hx.trans haz)⟩

theorem hits_compact {c : ℕ} (H : ∀ m, Hits L ρ c m) :
    ∃ i : Fin c, Fixed (base i.val) ρ ∧ base i.val = L := by
  by_contra hn
  have missing (i : Fin c) : ∃ n, Fixed (base i.val) ρ →
      ¬ ∀ x : List Bool, x.length ≤ n → (x ∈ base i.val ↔ x ∈ L) := by
    by_contra! h
    exact hn ⟨i,(h 0).1,Set.ext fun x => (h x.length).2 x le_rfl⟩
  choose n hn' using missing
  obtain ⟨i,hi,he⟩ := H (univ.sup n)
  exact hn' i hi (fun x hx => he x (hx.trans (le_sup (f := n) (mem_univ _))))

theorem bounded :
    (∃ c, ∀ m, least L ρ m ≤ c) ↔ L ∈ P encBits ∧ Fixed L ρ := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨i,hi,rfl⟩ := hits_compact (fun m => least_le.mp (hc m))
    exact ⟨Uniform.Search.base_poly _,hi⟩
  rintro ⟨hp,hf⟩
  obtain ⟨i,rfl⟩ := Uniform.Search.exhaustive hp
  exact ⟨i+1,fun _ => least_le.mpr
    ⟨⟨i,Nat.lt_succ_self _⟩,hf,fun _ _ => Iff.rfl⟩⟩

end UniformCost

end QGCT.Catalog.Split
