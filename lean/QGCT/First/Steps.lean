module

public import QGCT.First.Sparse

/-!
# What the sparse machine can observe at a given head position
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

def From (d : Desc) (x : List ℕ) (t p q : ℕ) (out : List ℕ) : Prop :=
  let c := (stepOut d x)^[t] (⟨some q,p,[]⟩,out)
  (c.2,c.1.state.isNone) = ([1],true)

theorem begin_iff (d : Desc) (h : d.tapes = 0) (x : List ℕ) (t : ℕ) :
    Accepts d x t ↔ From d x t 1 d.q₀ [] := by
  simp only [Accepts,simulate,init,h,List.replicate_zero,From]

def Hit (d : Desc) (s q : ℕ) (r : Entry) :=
  locate d ⟨q,some s,[]⟩ = some r ∧ Live r.2

theorem hit_used {d : Desc} {s q : ℕ} {r : Entry} (h : Hit d s q r) :
    used d (some s) r ∧ r.1.state = q := by
  obtain ⟨hm,hk⟩ := locate_spec h.1
  exact ⟨⟨hm,by rw [hk],h.2⟩,by rw [hk]⟩

theorem forced {d : Desc} {s : ℕ} {r : Entry} (hu : Unique d s) {q : ℕ}
    (h : Hit d s q r) :
    r.2.inputTape = .pos ∧ ∃ b : ℕ, r.2.state = some b := by
  obtain ⟨u,hm,he⟩ := hu
  rw [he r (hit_used h).1]
  exact ⟨hm.2.1,Option.ne_none_iff_exists'.mp hm.2.2⟩

theorem same_source {d : Desc} {s : ℕ} {a b : Entry} {q q' : ℕ}
    (hu : Unique d s) (ha : Hit d s q a) (hb : Hit d s q' b) : q = q' := by
  obtain ⟨_,_,he⟩ := hu
  rw [← (hit_used ha).2, ← (hit_used hb).2,he a (hit_used ha).1,he b (hit_used hb).1]

theorem proceed {d : Desc} {s q q' : ℕ} {r : Entry} (h : Hit d s q r)
    (hm : r.2.inputTape = .pos) (hr : r.2.state = some q')
    {x : List ℕ} {p : ℕ} (hx : inputSymbol x p = some s) (t : ℕ) (out : List ℕ) :
    From d x (t+1) p q out ↔ From d x t (p+1) q' (out ++ r.2.output.toList) := by
  have hs := h.1
  unfold locate at hs
  simp only [From,Function.iterate_succ_apply,stepOut,Universal.step,SCfg.key,
    List.map_nil,hx,hs,Act.apply,applyTapes,hm,hr,moveInput,Option.isSome_some,
    or_true,ite_true]

theorem silent {d : Desc} {s q : ℕ} (hn : ¬ ∃ r, Hit d s q r)
    {x : List ℕ} {p : ℕ} (hx : inputSymbol x p = some s) (t : ℕ) (out : List ℕ) :
    From d x (t+1) p q out ↔ out = [1] := by
  let c : SCfg := ⟨some q,p,[]⟩
  have h : (Universal.step d x c).1.state = none ∧ (Universal.step d x c).2 = none := by
    simp only [c,Universal.step,SCfg.key,List.map_nil,hx]
    split
    · exact ⟨rfl,rfl⟩
    next r hr =>
      have hnl : ¬ Live r.2 := fun hl => hn ⟨r,hr,hl⟩
      unfold Live at hnl
      push Not at hnl
      exact hnl
  have he : (stepOut d x)^[t] (stepOut d x (c,out)) = stepOut d x (c,out) :=
    Function.iterate_fixed (stepOut_of_state_eq_none h.1 _) _
  rw [From,Function.iterate_succ_apply,he]
  simp [stepOut,h.1,h.2,c]
end QGCT.First
