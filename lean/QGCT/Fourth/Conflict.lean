module

public import QGCT.Fourth.Reset
public import QGCT.First.Loop

/-!
# A forced return on input one and an incompatible silent halt
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Fourth

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First
open QGCT.Transit (Edit Forbidden marks bans prevents limited)
variable {d : Desc} {r : Entry} {i n t : ℕ}
open QGCT.Transit (observed)
variable {c : SCfg} {x y o : List ℕ} {b : Option ℕ} {a e : Entry}

theorem restart (hd : Narrow d) (he : fires d (init d) (some 1) e)
    (ht : Test d 1 (t+2)) :
    let c := runAct (init d) (some 1) e
    c.inputPos = 2 ∧ fresh d c ∧ e.2.output = none := by
  let u := runAct (init d) (some 1) e
  have hp : u.inputPos = 2 := by
    rw [show u.inputPos = moveInput 1 (some 1) e.2.inputTape by rfl,
      (hd.moves _ (he.takes (complete _))).1]
    rfl
  have hy := (he.next (o:=[]) (t:=t+1)
    (by rfl : inputSymbol [1,1,1,0] (init d).inputPos = some 1)).mp ht.1
  have hn := mt (he.next (o:=[]) (t:=t+1)
    (by rfl : inputSymbol [1,1,0,0] (init d).inputPos = some 1)).mpr ht.2
  have hx : inputSymbol [1,1,1,0] u.inputPos = some 1 := by rw [hp]; rfl
  have hx' : inputSymbol [1,1,0,0] u.inputPos = some 1 := by rw [hp]; rfl
  have hh : ∃ r, fires d u (some 1) r := by
    by_contra h
    exact hn ((silent h hx').mpr ((silent h hx).mp hy))
  obtain ⟨r,hr⟩ := hh
  have hf := one_origin hd he hr (correct_width (complete _) _ _)
  refine ⟨hp,hf,?_⟩
  have hb := limit (((he.again hf).next hx).mp hy)
  cases ho : e.2.output with
  | none => rfl
  | some j => simp [ho] at hb

theorem forced_singleton {s m : ℕ} (hd : Narrow d) (hb : Accepts d [] (s+2))
    (ht : Test d 1 (m+2)) (t : ℕ) : Accepts d [1] (t+3) := by
  obtain ⟨a,ha⟩ := initial hb
  obtain ⟨e,he⟩ := initial ht.1
  change fires d (init d) none a at ha
  change fires d (init d) (some 1) e at he
  obtain ⟨ho,hn⟩ := no_return hd ha hb
  obtain ⟨hp,hf,hw⟩ := restart hd he ht
  let u := runAct (init d) (some 1) e
  have hx : inputSymbol [1] u.inputPos = none := by
    rw [show u.inputPos = 2 from hp]
    rfl
  have hc := correct_width (correct_width (complete d) (some 1) e) none a
  have hu := either hd ha he hc (fun h => hn (erase_history h))
  apply (he.next (t:=t+2) (o:=[]) (by rfl : inputSymbol [1] (init d).inputPos = some 1)).mpr
  apply ((ha.again hf).next hx).mpr
  exact (silent hu rfl).mpr (by simp [ho,hw])

theorem failure (hd : Narrow (descAt i)) : ¬Matches sat 4 i := by
  intro h
  have hi : 1 ≤ i := by
    have := first_gap (restrict sat 4 h (by decide : 2 ≤ 4))
    have := Ladner.length_word_lt i
    omega
  have h₀ : 2 ≤ Ladner.clock i 0 := le_trans (by decide : 2 ≤ (2*0+2)^1)
    (Nat.pow_le_pow_right (by decide) hi)
  have h₁ : 3 ≤ Ladner.clock i 1 := le_trans (by decide : 3 ≤ (2*1+2)^1)
    (Nat.pow_le_pow_right (by decide) hi)
  have h₄ : 2 ≤ Ladner.clock i 4 := le_trans (by decide : 2 ≤ (2*4+2)^1)
    (Nat.pow_le_pow_right (by decide) hi)
  have hb : Accepts (descAt i) [] (Ladner.clock i 0) :=
    (matched h (w:=[]) (by simp)).mpr nil_yes
  have ht : Test (descAt i) 1 (Ladner.clock i 4) := First.through_four h true
  have hn : ¬Accepts (descAt i) [1] (Ladner.clock i 1) :=
    mt (matched h (w:=[true]) (by simp)).mp (one_no _)
  obtain ⟨s,hs⟩ : ∃ s, Ladner.clock i 0 = s+2 := ⟨_,(Nat.sub_add_cancel h₀).symm⟩
  obtain ⟨m,hm⟩ : ∃ m, Ladner.clock i 4 = m+2 := ⟨_,(Nat.sub_add_cancel h₄).symm⟩
  obtain ⟨t,hu⟩ : ∃ t, Ladner.clock i 1 = t+3 := ⟨_,(Nat.sub_add_cancel h₁).symm⟩
  rw [hs] at hb
  rw [hm] at ht
  rw [hu] at hn
  exact hn (forced_singleton hd hb ht t)
end QGCT.Fourth
