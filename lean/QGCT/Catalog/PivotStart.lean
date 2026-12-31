module

public import QGCT.Catalog.PivotRaw

/-!
# Four temporary wires suffice for each parity selector

Every temporary wire determines its original first gate on one
slice of the extra bit, up to complementation. This prevents even
intermediate wires of distinct selectors from coinciding.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Pivot

variable {n : ℕ}

inductive Stage where
  | base
  | either
  | both
  | missing

def pattern : Stage → Bool → Bool → Bool
  | .base,u,_ => u
  | .either,u,t => u || t
  | .both,u,t => u && t
  | .missing,u,t => !(u && t)

theorem recover (s : Stage) : ∃ t d : Bool, ∀ u, (pattern s u t ^^ d) = u := by
  cases s <;> decide

theorem pattern_surj (s : Stage) (v : Bool) : ∃ u t, pattern s u t = v := by
  cases s <;> cases v <;> decide

theorem pattern_fiber (s : Stage) (v : Bool) :
    (∃ u, ∀ t, pattern s u t = v) ∨
    (∃ t, ∀ u, pattern s u t = v) ∨
    (∀ u t, pattern s u t = v → (u ^^ t) = false) := by
  cases s <;> cases v <;> decide

variable (e : Fin (n+1) ↪ Fin m)

def wire (a : Index n) (s : Stage) : BooleanFunction m :=
  fun x => pattern s (raw a (extract e x)) (x (e 0))

def start (a : Index n) : Pool m := Set.range (wire e a)

theorem wire_separate {a z : Index n} (hne : a ≠ z) (s j : Stage) :
    wire e a s ≠ wire e z j := by
  intro h
  obtain ⟨t,d,hd⟩ := recover s
  refine raw_separate hne ⟨fun u => pattern j u t ^^ d, funext fun y => ?_⟩
  have he := congrFun h (place e y t (fun _ => false))
  simp only [wire,extract_place,place_at] at he
  change (pattern j (raw z y) t ^^ d) = raw a y
  rw [← he,hd]

theorem first_gate (a : Index n) : Next (inputs m) (wire e a .base) := by
  have hp (i : Fin n) : (fun x : BitString m => x (e i.succ)) ∈ inputs m := ⟨_,rfl⟩
  change Next (inputs m) (fun x => Single.pair a.1 a.2 (extract e x))
  unfold Single.pair
  split_ifs
  · exact Next.not (hp a.1)
  · exact Next.and (hp a.1) (hp a.2)
  exact Next.or (hp a.1) (hp a.2)

theorem ready (a : Index n) (A : Pool m) (h : ClosedInside (start e a) A) :
    Next A (sel e a) := by
  have hr : wire e a .base ∈ A := h.step ⟨.base,rfl⟩ ((first_gate e a).mono h.input)
  have ht : (fun x : BitString m => x (e 0)) ∈ A := h.input ⟨_,rfl⟩
  have ho : wire e a .either ∈ A := h.step ⟨.either,rfl⟩ (Next.or hr ht)
  have hu : wire e a .both ∈ A := h.step ⟨.both,rfl⟩ (Next.and hr ht)
  have hn : wire e a .missing ∈ A := h.step ⟨.missing,rfl⟩ (Next.not hu)
  have he : sel e a = fun x => wire e a .either x && wire e a .missing x := by
    funext x
    simp only [sel,wire,pattern]
    cases raw a (extract e x) <;> cases x (e 0) <;> rfl
  rw [he]
  exact Next.and ho hn

end Pivot

end QGCT.Catalog
