module

public import QGCT.Fourth.Blank

/-!
# Erasing prior tape contents can only preserve a return to all blanks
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

def zeroTape : Tape := ⟨0,[],[]⟩

theorem erase_cell {v : Tape} {e : Edit} (he : (v.apply e).read = none) :
    (zeroTape.apply e).read = none := by
  rcases e with ⟨_|a,m⟩
  · cases m <;> rfl
  cases m <;> first | rfl | exact he

theorem erase_all {ts : List Tape} (es : List Edit)
    (h : (applyTapes ts es).map Tape.read = List.replicate n none) :
    (applyTapes (List.replicate n zeroTape) es).map Tape.read = List.replicate n none := by
  induction n generalizing ts es with
  | zero => rfl
  | succ n ih =>
    cases es with
    | nil => simp [List.replicate_succ,applyTapes,zeroTape,Tape.read]
    | cons e es =>
      cases ts with
      | nil => simp [applyTapes,List.replicate_succ] at h
      | cons v ts =>
        rw [applyTapes,List.map_cons,List.replicate_succ,List.cons.injEq] at h
        rw [List.replicate_succ,applyTapes,List.map_cons,List.replicate_succ,
          erase_cell h.1,ih _ h.2]

theorem erase_history (hf : fresh d (runAct c b a)) :
    fresh d (runAct (init d) b a) := by
  refine ⟨hf.1,?_⟩
  have hh : (init d).workTapes.map Tape.read = List.replicate d.tapes none := by
    simp [init,Tape.read]
  rw [hh]
  exact erase_all _ (hf.2.trans hh)

theorem one_origin (hd : Narrow d) (ha : fires d (init d) (some 1) a)
    (he : fires d c (some 1) e) (hc : adequate d c) : fresh d c :=
  he.place ha (congrArg Prod.fst (hd.one _ _ (he.takes hc) (ha.takes (complete _))))

theorem either (hd : Narrow d) (ha : fires d (init d) none a)
    (hb : fires d (init d) (some 1) e) (hc : adequate d c)
    (hf : ¬fresh d c) : ¬∃ r, fires d c (inputSymbol [1] c.inputPos) r := by
  rintro ⟨r,h⟩
  have hh (p : ℕ) : inputSymbol [1] p = none ∨ inputSymbol [1] p = some 1 := by
    match p with
    | 0 => exact .inl rfl
    | 1 => exact .inr rfl
    | k+2 => exact .inl (by simp [inputSymbol,List.drop_eq_nil_of_le])
  rcases hh c.inputPos with hx|hx <;> rw [hx] at h
  · exact hf (blank_origin hd ha h hc)
  exact hf (one_origin hd hb h hc)
end QGCT.Fourth
