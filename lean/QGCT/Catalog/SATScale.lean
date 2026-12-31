module

public import QGCT.Catalog.SATUpper
public import QGCT.Catalog.SATBarrier

/-!
# A fixed quadratic window for the entire restricted-prefix transition

Each word length can use a different finite state tree to witness its
local cost. The underlying candidate languages are still the fixed
polynomially clocked programs. The two quantifiers must be kept apart.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open Lookup (cap)

variable {c : ℕ} {L : Set (List Bool)}

def price (L : Set (List Bool)) (m : ℕ) :=
  Nat.find (show ∃ b, Cheap L m b from ⟨_,Lookup.universal L m⟩)

theorem Cheap.mono {a : ℕ} (H : Cheap L m a) (h : a ≤ b) : Cheap L m b := by
  obtain ⟨k,Q,hQ,M,T,S,hM,ht⟩ := H
  exact ⟨k,Q,hQ,M,T,S,hM,ht.trans h⟩

theorem price_le : price L m ≤ b ↔ Cheap L m b := by
  unfold price
  exact ⟨fun h => Cheap.mono (Nat.find_spec _) h,fun h => Nat.find_min' _ h⟩

theorem ceiling (L : Set (List Bool)) (m : ℕ) :
    price L m ≤ cap m := price_le.mpr (Lookup.universal L m)

theorem table_floor (H : ∀ d p, Table L d p) (m : ℕ) :
    (m-219)^2 ≤ 32*price L m := by
  obtain ⟨_,_,_,_,_,_,hM,hb⟩ := price_le.mp (le_refl (price L m))
  exact (hM.product (fun d p _ => H d p)).trans (Nat.mul_le_mul_left _ hb)

theorem sat_window (m : ℕ) :
    (m-219)^2 ≤ 32*price sat.language m ∧ price sat.language m ≤ cap m :=
  ⟨table_floor sat_table m,ceiling _ _⟩

theorem universal_comparison (L : Set (List Bool)) (hm : 440 ≤ m) :
    price L m ≤ 128*price sat.language m := by
  calc
    _ ≤ cap m := ceiling L m
    _ ≤ (2*(m-219)) * (2*(m-219)) := by
      unfold cap
      exact Nat.mul_le_mul (by omega) (by omega)
    _ = 4*(m-219)^2 := by ring
    _ ≤ 4*(32*price sat.language m) := Nat.mul_le_mul_left _ (sat_window m).1
    _ = _ := by ring

theorem Covers.raise {a : ℕ} (H : Covers c m a) (h : a ≤ b) : Covers c m b := by
  intro x hx hn
  obtain ⟨i,hi,he,hb⟩ := H x hx hn
  exact ⟨i,hi,he,hb.mono h⟩

theorem Covers.cap (H : Covers c m b) : Covers c m (Lookup.cap m) := by
  intro x hx hn
  obtain ⟨i,hi,he,_⟩ := H x hx hn
  exact ⟨i,hi,he,Lookup.universal _ _⟩

theorem saturation (hb : cap m ≤ b) : Covers c m b ↔ ∃ a, Covers c m a :=
  ⟨fun h => ⟨b,h⟩,fun ⟨_,h⟩ => h.cap.raise hb⟩

theorem transition (c m : ℕ) :
    (∀ b, ¬ Covers c m b) ∨
      ∃ k, (m-219-16*c)^2 ≤ 32*k ∧ k ≤ cap m ∧ ∀ b, Covers c m b ↔ k ≤ b := by
  by_cases h : ∃ b, Covers c m b
  · have hu := Nat.find_spec h
    exact Or.inr ⟨Nat.find h,hu.bound,Nat.find_min' h hu.cap,
      fun _ => ⟨Nat.find_min' h,hu.raise⟩⟩
  exact Or.inl (not_exists.mp h)

theorem fixed_budget :
    YonedaAI.UniformGoal ↔ ∀ c, ∃ n, ∀ m ≥ n, ¬ Covers c m (cap m) := by
  rw [unrestricted]
  exact forall_congr' fun _ => exists_congr fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => ⟨fun h => h _,fun h _ he => h he.cap⟩

end QGCT.Catalog.Split
