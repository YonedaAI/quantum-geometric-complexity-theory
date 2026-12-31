module

public import QGCT.Cycles.TrackRank

/-!
# Linear signals in the classes of a switching network

These relations forget invertibility at intermediate stages. Thus any
obstruction they supply remains valid for arbitrary invertible mixing.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}
variable {K : Type*} [Field K] [Fintype X]
    {D E : Network α X} {g : Stage α X}
    {u v w : X → Y → K}

def Mix (S : Set α) (g : Stage α X) (u v : X → Y → K) : Prop :=
  ∀ x, ∃ a : X → K, (∀ z, a z ≠ 0 → g.tag S z=g.tag S x) ∧
    ∀ i, v x i=∑ z, a z*u z i

def Evolves (S : Set α) : Network α X → (X → Y → K) → (X → Y → K) → Prop
  | [],u,v => u=v
  | g::D,u,v => ∃ w, Mix S g u w ∧ Evolves S D w v

theorem Evolves.append : Evolves S (D++E) u v ↔
    ∃ w, Evolves S D u w ∧ Evolves S E w v := by
  induction D generalizing u with
  | nil => simp [Evolves]
  | cons g D ih =>
    simp only [List.cons_append,Evolves,ih]
    exact ⟨fun ⟨a,ha,b,hb,h⟩ => ⟨b,⟨a,ha,hb⟩,h⟩,fun ⟨b,⟨a,ha,hb⟩,h⟩ => ⟨a,ha,b,hb,h⟩⟩

theorem Evolves.single : Evolves S [g] u v ↔ Mix S g u v := by simp [Evolves]

theorem Evolves.of_schedule (z : ℕ → X → Y → K)
    (h : ∀ k, k<D.length → Mix S (layer D (k+1)) (z k) (z (k+1))) :
    Evolves S D (z 0) (z D.length) := by
  induction D generalizing z with
  | nil => rfl
  | cons g D ih =>
    exact ⟨z 1,h 0 (Nat.zero_lt_succ _), ih (fun k => z (k+1))
      (fun k hk => h (k+1) (Nat.succ_lt_succ hk))⟩

theorem Mix.vanish (h : Mix S g u v) (x : X) (i : Y)
    (hz : ∀ z, g.tag S z=g.tag S x → u z i=0) : v x i=0 := by
  obtain ⟨a,ha,he⟩ := h x
  rw [he]
  exact sum_eq_zero fun z _ => by
    by_cases h0 : a z=0
    · rw [h0,zero_mul]
    rw [hz z (ha z h0),mul_zero]

theorem Mix.isolate (h : Mix S g u v) (x t : X)
    (hz : ∀ z, g.tag S z=g.tag S x → z≠t → ∀ i, u z i=0) :
    ∃ c : K, ∀ i, v x i = c*u t i := by
  obtain ⟨a,ha,he⟩ := h x
  refine ⟨a t,fun i => ?_⟩
  rw [he,sum_eq_single t]
  · intro z _ ht
    by_cases h0 : a z=0
    · rw [h0,zero_mul]
    rw [hz z (ha z h0) ht i,mul_zero]
  simp

theorem Mix.singleton (h : Mix S g u v) (x : X)
    (hz : ∀ z, g.tag S z=g.tag S x → z=x) :
    ∃ c : K, ∀ i, v x i = c*u x i :=
  h.isolate x x (fun z h' hn => (hn (hz z h')).elim)

end Switching

end QGCT.Cycles
