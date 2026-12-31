module

public import QGCT.Gap.GuardPackPrograms

/-!
# Recovering Boolean constants without changing the gate count

Any program containing a NOT line makes a complementary
pair available. A binary gate yielding a new constant from
old operands can use such a pair. If the old operands are
monotone, the constant must already have been available.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Constants

variable {p : Program signature n k} {q : Program signature n m} {i d : ℕ}
  {s : Program signature r i} {u v : Wire n} {c : Bool}


theorem prior (p : Program signature n k) (l : Line signature n k) :
    available interpretation p ⊆ available interpretation (p.gate l) := by
  rintro _ ⟨w,rfl⟩
  cases w with
  | input j => exact ⟨.input j,rfl⟩
  | gate j => exact ⟨.gate j.castSucc,by rw [Program.wireFunction_gate,
      Program.wireFunction_gate,Program.gateFunction_gate_castSucc]⟩

def Pair (s : Program signature r i) : Prop :=
  ∃ f ∈ available interpretation s, Bool.not ∘ f ∈ available interpretation s

theorem pair (ht : 0 < s.cost notCost) : Pair s := by
  induction s with
  | empty => exact (Nat.lt_irrefl 0 ht).elim
  | gate s l ih =>
    rw [Program.cost_gate] at ht
    by_cases h : 0 < s.cost notCost
    · obtain ⟨f,hf,hg⟩ := ih h
      exact ⟨_,prior _ _ hf,prior _ _ hg⟩
    obtain ⟨o,v⟩ := l
    change 0 < s.cost notCost + notCost o at ht
    have ho : o = .not := by
      have hh : 0 < notCost o := by omega
      cases o <;> first | rfl | exact (Nat.lt_irrefl 0 hh).elim
    subst o
    exact ⟨_,prior _ _ ⟨v 0,rfl⟩,⟨.gate (Fin.last _),by
      rw [Program.wireFunction_gate,Program.gateFunction_gate_last]; rfl⟩⟩

def Stores (p : Program signature n k) (s : Program signature r i) :=
  ∀ c : Bool, (fun _ => c) ∈ available interpretation p → (fun _ => c) ∈ available interpretation s

def Clean (p : Program signature n k) (q : Program signature n m) :=
  ∀ f ∈ available interpretation p, ¬Static f → f ∈ available interpretation q

theorem corner (hp : u ∈ available interpretation p)
    (hc : u ≠ fun _ => c) (hq : Clean p q) (ht : q.cost notCost = 0) :
    u (fun _ => !c) = !c := by
  have hm : Monotone u := by
    by_cases hs : Static u
    · obtain ⟨b,rfl⟩ := hs
      exact monotone_const
    exact static_rank (Nat.eq_zero_of_le_zero ((lower_not (hq _ hp hs)).trans ht.le))
  by_contra hn
  apply hc
  funext x
  cases c with
  | false =>
    have hh := hm (show x ≤ (fun _ => true) from le_top)
    simp at hn
    exact le_antisymm (by simpa [hn] using hh) bot_le
  | true =>
    have hh := hm (show (fun _ => false) ≤ x from bot_le)
    simp at hn
    exact le_antisymm le_top (by simpa [hn] using hh)

theorem binary (F : Bool → Bool → Bool) (hd : ∀ b, F b b = b)
    (hs : ∀ b c, F b c = F c b) (hu : u ∈ available interpretation p)
    (hv : v ∈ available interpretation p) (he : ∀ x, F (u x) (v x) = c)
    (hq : Clean p q) (hw : Stores p s) (ht : q.cost notCost ≤ s.cost notCost) :
    ∃ x ∈ available interpretation s, ∃ y ∈ available interpretation s, ∀ z, F (x z) (y z) = c := by
  by_cases hh : (fun _ => c) ∈ available interpretation p
  · exact ⟨_,hw _ hh,_,hw _ hh,fun _ => hd _⟩
  have hn : u ≠ fun _ => c := fun h => hh (h ▸ hu)
  have hn' : v ≠ fun _ => c := fun h => hh (h ▸ hv)
  have h : 0 < s.cost notCost := by
    by_contra! h
    have h₀ := Nat.eq_zero_of_le_zero (ht.trans h)
    have he' := he (fun _ => !c)
    rw [corner hu hn hq h₀,corner hv hn' hq h₀,hd] at he'
    exact Bool.not_ne_self c he'
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  have hv' : v x = c := by
    by_contra hh'
    have hv' : u x = v x := by
      change u x ≠ c at hx
      revert hx hh'
      cases c <;> cases u x <;> cases v x <;> decide
    apply hh'
    simpa only [hv',hd] using he x
  have hcx := he x
  rw [hv'] at hcx
  have hf (b : Bool) : F b (!b) = c := by
    change u x ≠ c at hx
    have ha := hs c (u x)
    revert ha hcx hx
    cases c <;> cases b <;> cases u x <;> simp
    all_goals grind
  obtain ⟨w,hw,hw'⟩ := pair h
  exact ⟨w,hw,_,hw',fun z => hf (w z)⟩

end Constants

end QGCT.Gap.PairTests.Isolation.Guard
