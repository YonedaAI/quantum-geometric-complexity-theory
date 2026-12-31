module

public import QGCT.Catalog.SATRoute

/-!
# One common finite fair-bit table for all inputs

At fixed running time T a square table with T rows and columns
suffices. Each input may follow a different path through this table.
The induced law of a length-T branch is exactly uniform.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Coins

open Trail

variable {P : MultiTapePTM k Bool Q} {x y z ca cb cc : List Bool}
  {a : Cfg k Bool Q x} {b' : Cfg k Bool Q y} {c : Cfg k Bool Q z}
  {e : Bool} {i : Addr} {σ : Addr → Bool}

def grid (t : ℕ) : Finset Addr := range t ×ˢ range t

abbrev Table (t : ℕ) := ↥(grid t) → Bool

theorem contained (P : MultiTapePTM k Bool Q) (p : ℕ) (a : Cfg k Bool Q x)
    (i : Addr) (ca : List Bool) (ht : i.1 + i.2 + ca.length ≤ T) :
    (route P p a i ca).toFinset ⊆ grid T := by
  induction ca generalizing i a with
  | nil => simp [route]
  | cons e l ih =>
    simp only [List.length_cons] at ht
    rw [route,List.toFinset_cons,insert_subset_iff]
    refine ⟨by simp [grid]; omega,ih _ _ ?_⟩
    unfold advance
    split <;> simp only <;> omega

theorem draw_exists (P : MultiTapePTM k Bool Q) (p : ℕ) (a : Cfg k Bool Q x)
    (σ : Table T) :
    ∃ u : BitString T, Match P p (expand σ) a (0,0) (List.ofFn u) := by
  obtain ⟨l,hl,hm⟩ := matching P p (expand σ) a (0,0) T
  subst T
  exact ⟨l.get,by rw [List.ofFn_get]; exact hm⟩

def draw (P : MultiTapePTM k Bool Q) (p : ℕ) (a : Cfg k Bool Q x)
    (σ : Table T) : BitString T := (draw_exists P p a σ).choose

theorem draw_ok (P : MultiTapePTM k Bool Q) (p : ℕ) (a : Cfg k Bool Q x) (σ : Table T) :
    Match P p (expand σ) a (0,0) (List.ofFn (draw P p a σ)) :=
  (draw_exists P p a σ).choose_spec

theorem draw_eq (P : MultiTapePTM k Bool Q) (p : ℕ) (a : Cfg k Bool Q x)
    (σ : Table T) (u : BitString T) :
    draw P p a σ = u ↔ Match P p (expand σ) a (0,0) (List.ofFn u) := by
  constructor
  · rintro rfl
    exact draw_ok P p a σ
  · intro h
    exact List.ofFn_injective (unique (draw_ok P p a σ) h (by simp))

theorem draw_count (P : MultiTapePTM k Bool Q) (p : ℕ) (a : Cfg k Bool Q x)
    (u : BitString T) :
    #{σ : Table T | draw P p a σ = u} = 2^((grid T).card - T) := by
  simp only [draw_eq,Match]
  simpa only [List.length_ofFn] using table_card (route_nodup P p a (0,0) (List.ofFn u))
    (route_length ..) (contained P p a (0,0) (List.ofFn u) (T := T) (by simp))

theorem sum_draw (P : MultiTapePTM k Bool Q) (p : ℕ) (a : Cfg k Bool Q x)
    (f : BitString T → ℝ) :
    ∑ σ : Table T, f (draw P p a σ) =
      (2:ℝ)^((grid T).card-T) * ∑ u, f u := by
  rw [← sum_fiberwise univ (draw P p a) (fun σ => f (draw P p a σ)),mul_sum]
  refine sum_congr rfl (fun u _ => ?_)
  calc
    _ = ∑ _σ ∈ univ.filter (fun σ : Table T => draw P p a σ = u), f u :=
        sum_congr rfl fun σ hσ => congrArg f (mem_filter.mp hσ).2
    _ = _ := by rw [sum_const,nsmul_eq_mul,draw_count]; push_cast; rfl


end Coins

end QGCT.Catalog.Split
