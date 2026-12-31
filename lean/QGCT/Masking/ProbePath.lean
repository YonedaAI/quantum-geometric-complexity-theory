module

public import QGCT.Masking.ProbeIsolation

/-!
# A short path separating normalized rows

All words have a common value at the anchor. Hence agreement of all
the relative signs on a connected path containing that anchor implies
agreement on its entire vertex set.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

namespace Positions.Stencil

variable {X : Type*} [DecidableEq X] {k : ℕ} {S : Finset (X → Bool)}

theorem path (hs : 1 < S.card) (hc : S.card ≤ 2^k)
    (a : X) (ha : ∀ r ∈ S, r a = false) :
    ∃ d, 0 < d ∧ d ≤ k ∧ ∃ z : Fin (d+1) ↪ X, ∃ r ∈ S,
      ∀ s ∈ S, s ≠ r → ∃ i, step z r s i = 0 := by
  classical
  obtain ⟨r,hr,D,hd,hi⟩ := isolate (card_pos.mp (by omega : 0 < S.card)) hc
  let T := insert a D
  have ht : 1 < T.card := by
    by_contra! h
    have hh (u : X → Bool) (hu : u ∈ S) : r = u := by
      apply hi u hu
      intro x hx
      have he : x = a := card_le_one.mp h _ (mem_insert_of_mem hx) _ (mem_insert_self _ _)
      rw [he,ha r hr,ha u hu]
    exact hs.not_ge (card_le_one.mpr fun u hu v hv => (hh u hu).symm.trans (hh v hv))
  let d := T.card-1
  have he : d+1 = T.card := by unfold d;omega
  let e := (finCongr he).trans T.equivFin.symm
  let z : Fin (d+1) ↪ X := ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective⟩
  have hz (x : X) (hx : x ∈ T) : ∃ i, z i = x :=
    ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  have hu : T.card ≤ D.card+1 := card_insert_le _ _
  refine ⟨d,by omega,by omega,z,r,hr,?_⟩
  intro s hs hn
  by_contra! he'
  apply hn
  symm
  apply hi s hs
  intro x hx
  obtain ⟨i,hi⟩ := hz a (mem_insert_self _ _)
  obtain ⟨j,hj⟩ := hz x (mem_insert_of_mem hx)
  have hh := step_constant he' i j
  rw [hi,hj,ha r hr,ha s hs] at hh
  exact hh.mp rfl

variable {d : ℕ}

def perturb (z : Fin (d+1) ↪ X) (r : X → Bool) (i : Fin d) (x : X) : ℤ :=
  (if z i.castSucc = x then zs (r x) else 0) + (if z i.succ = x then zs (r x) else 0)

theorem endpoint_bound (u : Fin d → X) (hu : Function.Injective u) (r : X → Bool)
    (σ : Fin d → Fin 3) (x : X) :
    |∑ i, delta (σ i) * (if u i = x then zs (r x) else 0)| ≤ 1 := by
  by_cases hx : ∃ i, u i = x
  · obtain ⟨i,rfl⟩ := hx
    rw [sum_eq_single i]
    · have hh (j : Fin 3) (v : Bool) : |delta j * zs v| ≤ 1 := by
        fin_cases j <;> cases v <;> decide
      simpa using hh (σ i) (r (u i))
    · intro j _ hn
      simp [hu.ne hn]
    simp
  push Not at hx
  simp [hx]

def adjust (z : Fin (d+1) ↪ X) (r : X → Bool) (σ : Fin d → Fin 3) (x : X) : ℤ :=
  ∑ i, delta (σ i) * perturb z r i x

theorem adjust_bound (z : Fin (d+1) ↪ X) (r : X → Bool) (σ : Fin d → Fin 3) (x : X) :
    |adjust z r σ x| ≤ 2 := by
  simp only [adjust,perturb,mul_add,sum_add_distrib]
  apply (abs_add_le _ _).trans
  exact add_le_add
    (endpoint_bound (fun i : Fin d => z i.castSucc) (z.injective.comp (Fin.castSucc_injective _)) r σ x)
    (endpoint_bound (fun i : Fin d => z i.succ) (z.injective.comp (Fin.succ_injective _)) r σ x)

end Positions.Stencil

end QGCT.Masking
