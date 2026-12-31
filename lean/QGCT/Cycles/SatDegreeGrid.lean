module

public import QGCT.Cycles.SatProgression

/-!
# A finite prefix table with a common ceiling on all clock exponents

Each indexed machine is cut off at degree d+1. Even a single tested word
per input length suffices to force a linearly growing least budget for the
fixed description. Every finite prefix admits a lookup implementation.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Degree

open Cslib.Complexity.UniformDiagonalization
open _root_.Turing Turing.MultiTapeTM.Universal

variable {d m : ℕ} {A B D : Description}

open QGCT.Catalog.Split Filter

def extendsThrough (L : Set (List Bool)) (R : List Bool → Prop)
    (d i u : ℕ) :=
  ∀ x : List Bool, x.length ≤ u → R x → (limited d i x = true ↔ x ∈ L)

def admits (L : Set (List Bool)) (R : List Bool → Prop)
    (d c u : ℕ) := ∃ i : Fin c, extendsThrough L R d i.val u

theorem finite_fits (L : Set (List Bool)) (R : List Bool → Prop) (d u : ℕ) :
    ∃ c, admits L R d c u := by
  let Q := Lookup.Node u
  let eS : Q ↪ ℕ := (Fintype.equivFin Q).toEmbedding.trans Fin.valEmbedding
  let M := Lookup.tree L u
  let q := desc eS eBit M
  let i := slot q (d+1)
  let t (x : List Bool) := min u x.length + 1
  let f (x : List Bool) := MultiTapeTM.indicator L (x.take (u+1))
  have hr (x : List Bool) :
      (M.runFrom (M.initCfg x) (t x)).Halted ∧
      (M.runFrom (M.initCfg x) (t x)).output = [f x] :=
    ComputesInTimeAndSpace.runFrom_of_le (Lookup.local_run L x u) le_rfl
  refine ⟨i+1,⟨i,by omega⟩,?_⟩
  intro x hx _
  have ht : t x ≤ (2*x.length+2)^(d+1) :=
    le_trans (show t x ≤ 2*x.length+2 by unfold t; omega)
      (Nat.le_self_pow (by omega) _)
  change limited d (slot (desc eS eBit M) (d+1)) x = true ↔ _
  rw [slot_limited _ le_rfl,decide_eq_true_eq,Ladner.universal_desc_of_halted eS M hr ht]
  unfold f
  rw [List.take_of_length_le (by omega : x.length ≤ u+1)]
  by_cases he : x ∈ L <;> simp [MultiTapeTM.indicator,he,eBit.injective.eq_iff]

def least (L : Set (List Bool)) (R : List Bool → Prop) (d u : ℕ) :=
  Nat.find (finite_fits L R d u)

theorem least_le {L : Set (List Bool)} {R : List Bool → Prop} {u c : ℕ} :
    least L R d u ≤ c ↔ admits L R d c u := by
  refine ⟨fun hc => ?_,Nat.find_min' (finite_fits ..)⟩
  obtain ⟨i,hi⟩ := Nat.find_spec (finite_fits L R d u)
  exact ⟨i.castLE hc,hi⟩

def window (K : Type*) [Field K] (L : Set (List Bool)) (R : List Bool → Prop)
    (d u : ℕ) : Matrix (Fin (u+1)) (Fin (u+1)) K :=
  .of fun c j => if admits L R d c.val j.val then 1 else 0

theorem window_eq (K : Type*) [Field K] (L : Set (List Bool)) (R : List Bool → Prop)
    (d u : ℕ) : window K L R d u = staircase K (least L R d) u := by
  ext i j
  simp only [window,staircase,Matrix.of_apply,least_le]

variable (P : Mark A B)

def tracked (m : ℕ) (x : List Bool) := ∃ i, x = test P m i

theorem threshold {R : List Bool → Prop} (hD : disagrees P D d m) (hm : 4 ≤ m)
    (hR : ∀ x, tracked P m x → R x) (u : ℕ) :
    u < least D.language R d (m+u) := by
  apply lt_of_not_ge
  intro h
  obtain ⟨i,hi⟩ := least_le.mp h
  have hh : (test P m i).length ≤ m+u := by
    rw [test,P.length _ (by omega)]
    omega
  have := (hi _ hh (hR _ ⟨_,rfl⟩)).trans (hD i)
  cases h : limited d i (test P m i) <;> simp [h] at this

theorem window_unbounded (L : Set (List Bool)) (R : List Bool → Prop) (m d : ℕ)
    (h : ∀ u, u < least L R d (m+u)) (K : Type*) [Field K] :
    Tendsto (fun u => (window K L R d u).rank) atTop atTop := by
  simp_rw [window_eq]
  rw [stair_iff]
  rintro ⟨b,hb⟩
  exact (h b).not_ge (hb _)

theorem window_diverges {R : List Bool → Prop} (hD : disagrees P D d m) (hm : 4 ≤ m)
    (hR : ∀ x, tracked P m x → R x) (K : Type*) [Field K] :
    Tendsto (fun u => (window K D.language R d u).rank) atTop atTop :=
  window_unbounded _ R m d (threshold P hD hm hR) K

end Degree

end PrefixGeometry

end QGCT.Cycles
