module

public import QGCT.Transit.Splice

/-!
# Finite communication bound after the first possible halt must have occurred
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
open QGCT.Catalog.Split (Name sample span sample_length)
variable (R : Reader Q) (q : Q)

theorem valid_size (i j : Name t) : (first i ++ last j).length = span t 0 := by
  rw [← split,List.length_map,sample_length]

theorem columns [Fintype Q] (h : R.Tests q t T) (hb : ∀ x, R.bounded x)
    (hl : Fintype.card Q * (span t 0+2) ≤ T) :
    Function.Injective (fun i : Name t => R.sheet T q (first i)) := by
  intro i j he
  by_contra hn
  have hh : (first i).length = (first j).length := by simp [first]
  have ha := (h i j).mpr hn
  rw [split] at ha
  obtain ⟨s,hs⟩ := R.splice hh he (le_refl _) (.inl ⟨rfl,rfl⟩) ha
  have hc := R.shorten (hb _) (Nat.le_add_left _ _) (T:=T) (by rwa [valid_size]) hs
  rw [←split] at hc
  exact (h j j).mp hc rfl

def untimed (s : ℕ) := (s+2)^(s+1)

theorem limit [Fintype Q] (h : R.Tests q t T) (hb : ∀ x, R.bounded x)
    (hl : Fintype.card Q * (span t 0+2) ≤ T) : 2^t ≤ untimed (Fintype.card Q) := by
  have ht := Fintype.card_le_of_injective _ (R.columns q h hb hl)
  simp only [Fintype.card_fin,Sheet,Fintype.card_prod,Fintype.card_fun,Fintype.card_option] at ht
  simpa only [untimed,pow_succ,mul_comm] using ht

theorem mono : Monotone untimed := fun _ _ h =>
  (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ h))

end Reader
open QGCT.Catalog.Split (sample span sample_length sample_sat)

theorem saturated {i b m : ℕ} (h : Matches sat m i) (hl : limited (descAt i))
    (hb : span b 0 ≤ m)
    (ht : Fintype.card (State (descAt i)) * (span b 0+2) ≤ Ladner.clock i (span b 0)) :
    2^b ≤ Reader.untimed (Fintype.card (State (descAt i))) := by
  apply (reader _).limit (start (descAt i)) _ (safe_clock _) ht
  intro a c
  rw [simulate_exact hl]
  have hh := matched h (w:=sample 0 a c) ((sample_length ..).le.trans hb)
  rw [sample_length] at hh
  exact hh.trans (sample_sat ..)
end QGCT.Transit
