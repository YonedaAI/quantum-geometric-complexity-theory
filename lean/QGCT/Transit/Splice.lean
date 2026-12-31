module

public import QGCT.Transit.Time

/-!
# Removing the time field by splicing accepting paths
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Transit

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First
variable {Q : Type} {x y z : List ℕ} {p L T t : ℕ} {q : Q}
variable {d : Desc} {c : SCfg} {r : Entry}

namespace Reader
variable (R : Reader Q)

def success (x : List ℕ) (q : Q) (p : ℕ) := ∃ t, R.run x t q p = true

theorem earlier (h : R.success x (R.next x q p).1 (R.next x q p).2) :
    R.success x q p := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t+1,by simp only [run,ht,Bool.or_true]⟩

def continues (x z : List ℕ) : Option Q → Prop
  | none => True
  | some q => R.success (x++z) q (x.length+1)

theorem rejoin {e : Option Q} (hp : p ≤ x.length+1)
    (h : R.visit x T q p = some (t,e)) (hs : R.continues x z e) :
    R.success (x++z) q p := by
  induction T generalizing t p q with
  | zero =>
    rw [visit] at h
    split at h
    · cases h
      obtain rfl : p = x.length+1 := by omega
      exact hs
    split at h
    next ha => exact ⟨0,ha⟩
    contradiction
  | succ T ih =>
    rw [visit] at h
    split at h
    · cases h
      obtain rfl : p = x.length+1 := by omega
      exact hs
    rename_i hn
    split at h
    next ha => exact ⟨0,ha⟩
    simp only [delay,Option.map_eq_some_iff] at h
    obtain ⟨⟨u,w⟩,hv,he⟩ := h
    cases he
    have hl := Nat.le_of_not_gt hn
    apply R.earlier
    rw [R.before _ _ hl]
    exact ih ((R.right _ _ _).trans (Nat.succ_le_succ hl)) hv

abbrev Sheet (Q : Type) := Option (Option Q) × (Q → Option (Option Q))

def sheet (T : ℕ) (q : Q) (x : List ℕ) : Sheet Q :=
  ((R.visit x T q 1).map Prod.snd,fun u => (R.visit x T u x.length).map Prod.snd)

theorem ticket {q₀ : Q} (hx : x.length = y.length)
    (he : R.sheet T q₀ x = R.sheet T q₀ y) (hp : p = 1 ∧ q = q₀ ∨ p = x.length)
    {e : Option Q} (h : R.visit x T q p = some (t,e)) :
    ∃ u, R.visit y T q p = some (u,e) := by
  have hh : (R.visit x T q p).map Prod.snd = (R.visit y T q p).map Prod.snd := by
    rcases hp with ⟨rfl,rfl⟩|rfl
    · exact congrArg Prod.fst he
    have hu := congrFun (congrArg Prod.snd he) q
    simp only [sheet,←hx] at hu
    exact hu
  rw [h,Option.map_some] at hh
  obtain ⟨⟨s,a⟩,ha,rfl⟩ := Option.map_eq_some_iff.mp hh.symm
  exact ⟨s,ha⟩

theorem splice {q₀ : Q} (hx : x.length = y.length)
    (he : R.sheet T q₀ x = R.sheet T q₀ y) (ht : t ≤ T)
    (hp : p = 1 ∧ q = q₀ ∨ x.length ≤ p) (h : R.run (x++z) t q p = true) :
    R.success (y++z) q p := by
  induction t using Nat.strong_induction_on generalizing q p with
  | ind t ih =>
    by_cases hb : p ≤ x.length
    · have hd {s : ℕ} {e : Option Q} (h : R.visit x T q p = some (s,e)) :=
        R.ticket hx he (hp.imp_right fun hl => le_antisymm hb hl) h
      rw [R.exit _ _ _ _ ht _ _ (by omega)] at h
      rcases hv : R.visit x T q p with _|⟨s,_|a⟩
      · rw [hv,resolve] at h
        contradiction
      · obtain ⟨u,hu⟩ := hd hv
        exact R.rejoin (by omega) hu trivial
      have hs := R.paid hb hv
      obtain ⟨u,hu⟩ := hd hv
      apply R.rejoin (by omega) hu
      rw [hv,resolve] at h
      split at h
      · rw [continues,←hx]
        exact ih _ (by omega) (by omega) (.inr (by omega)) h
      contradiction
    cases t with
    | zero => exact ⟨0,h⟩
    | succ t =>
      have ha := R.after (z:=z) (q:=q) hx (Nat.lt_of_not_ge hb)
      have hu := R.left q p (inputSymbol (y++z) p)
      change p ≤ (R.next (y++z) q p).2+1 at hu
      simp only [run,Bool.or_eq_true,ha] at h
      rcases h with h|h
      · exact ⟨0,h⟩
      exact R.earlier (ih t (by omega) (by omega) (.inr (by omega)) h)

end Reader
end QGCT.Transit
