module

public import QGCT.First.Steps

/-!
# The four-bit tests force both transitions to return to the initial state
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.First

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix

def Test (d : Desc) (s t : ℕ) :=
  Accepts d [1,s,1,0] t ∧ ¬ Accepts d [1,s,0,0] t

theorem enter {d : Desc} {t : ℕ} (h : d.tapes = 0) (ht : Test d 1 t) :
    ∃ r, Hit d 1 d.q₀ r := by
  obtain ⟨r,hr,_,_,he⟩ := starts ht.1
  refine ⟨r,?_,hr.2.2⟩
  simp only [init,h,List.replicate_zero] at he
  exact he

theorem nextHit {d : Desc} {s q t : ℕ} {r : Entry} (h : d.tapes = 0)
    (he : Hit d 1 d.q₀ r) (hm : r.2.inputTape = .pos) (hr : r.2.state = some q)
    (ht : Test d s (t+2)) :
    ∃ u, Hit d s q u := by
  have hy := (begin_iff _ h _ _).mp ht.1
  have hn := mt (begin_iff _ h _ _).mpr ht.2
  rw [proceed he hm hr (by rfl : inputSymbol [1,s,1,0] 1 = some 1)] at hy
  rw [proceed he hm hr (by rfl : inputSymbol [1,s,0,0] 1 = some 1)] at hn
  by_contra hd
  rw [silent hd (by rfl : inputSymbol [1,s,1,0] 2 = some s)] at hy
  rw [silent hd (by rfl : inputSymbol [1,s,0,0] 2 = some s)] at hn
  exact hn hy

def Loop (d : Desc) (s : ℕ) (r : Entry) :=
  Hit d s d.q₀ r ∧ r.2.inputTape = .pos ∧ r.2.state = some d.q₀

theorem last {d : Desc} {q t : ℕ} {a b : Entry} (h : d.tapes = 0)
    (ha : Loop d 1 a) (he : Hit d 0 d.q₀ b) (hm : b.2.inputTape = .pos)
    (hr : b.2.state = some q) (ht : Test d 0 (t+3)) :
    (∃ c, Hit d 1 q c) ∨ (∃ c, Hit d 0 q c) := by
  have hy := (begin_iff _ h _ _).mp ht.1
  have hn := mt (begin_iff _ h _ _).mpr ht.2
  rw [proceed ha.1 ha.2.1 ha.2.2 (by rfl : inputSymbol [1,0,1,0] 1 = some 1),
      proceed he hm hr (by rfl : inputSymbol [1,0,1,0] 2 = some 0)] at hy
  rw [proceed ha.1 ha.2.1 ha.2.2 (by rfl : inputSymbol [1,0,0,0] 1 = some 1),
      proceed he hm hr (by rfl : inputSymbol [1,0,0,0] 2 = some 0)] at hn
  by_contra hd
  rw [silent (not_or.mp hd).1 (by rfl : inputSymbol [1,0,1,0] 3 = some 1)] at hy
  rw [silent (not_or.mp hd).2 (by rfl : inputSymbol [1,0,0,0] 3 = some 0)] at hn
  exact hn hy

theorem loops {d : Desc} {t : ℕ} (h : d.tapes = 0)
    (h₀ : Unique d 0) (h₁ : Unique d 1)
    (ht₀ : Test d 0 (t+3)) (ht₁ : Test d 1 (t+3)) :
    ∃ a b, Loop d 1 a ∧ Loop d 0 b := by
  obtain ⟨a,ha⟩ := enter h ht₁
  obtain ⟨hm,q,hq⟩ := forced h₁ ha
  obtain ⟨a',ha'⟩ := nextHit h ha hm hq ht₁
  obtain rfl := same_source h₁ ha' ha
  have hl : Loop d 1 a := ⟨ha,hm,hq⟩
  obtain ⟨b,hb⟩ := nextHit h ha hm hq ht₀
  obtain ⟨hm',p,hp⟩ := forced h₀ hb
  refine ⟨a,b,hl,hb,hm',?_⟩
  rcases last h hl hb hm' hp ht₀ with ⟨c,hc⟩|⟨c,hc⟩
  · rw [hp,same_source h₁ hc ha]
  rw [hp,same_source h₀ hc hb]
end QGCT.First
