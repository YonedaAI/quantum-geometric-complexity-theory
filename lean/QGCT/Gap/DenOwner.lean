module

public import QGCT.Gap.DenWiring

/-!
# Checking the unit packing by the types of the vertices

The label on a pair identifies its unique designated triangle
whenever one exists. Certain sides of the other constraints are
deliberately left unlabeled.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Chain

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {A F G : Family n} {T : Triple n} {D : Pair n} {w : Triple n → ℕ}



abbrev central (i : Fin (k+1)) : Index k := .inl i
abbrev bottom (r : Fin k) : Index k := .inr (.inl r)
abbrev bridge (p : Cell k) (i : Fin 3) : Index k := .inr (.inr (p,i))

def along (p : Cell k) (i : Fin 5) : Option (Index k) :=
  if i = 0 ∨ i = 1 then some (bridge p 0) else some (bridge p 2)

def localEdge (p q : Cell k) (i j : Fin 5) : Option (Index k) :=
  if i = 0 ∧ j = 0 then some (bottom p.1) else
  if i = 0 ∧ j = 1 ∧ p = q then some (bridge p 0) else
  if i = 1 ∧ j = 0 ∧ p = q then some (bridge p 0) else
  if i = 2 ∧ j = 2 then some (bridge (if next p = q then p else q) 1) else
  if i = 2 ∧ j = 3 then some (bridge q 1) else
  if i = 3 ∧ j = 2 then some (bridge p 1) else
  if i = 2 ∧ j = 4 then some (bridge p 2) else
  if i = 4 ∧ j = 2 then some (bridge q 2) else none

def label : Vertex k → Vertex k → Option (Index k)
  | .inl false, .inr (.inl i) => some (central i.1)
  | .inr (.inl i), .inl false => some (central i.1)
  | .inr (.inl i), .inr (.inl _) => some (central i.1)
  | .inr (.inl _), .inr (.inr (p,i)) => along p i
  | .inr (.inr (p,i)), .inr (.inl _) => along p i
  | .inr (.inr (p,i)), .inr (.inr (q,j)) => localEdge p q i j
  | _, _ => none

def code (x y : Fin (Size k)) : Option (Index k) :=
  label ((encode k).symm x) ((encode k).symm y)

theorem marked_main (i : Fin (k+1)) : Marked code (central i) (main i) := by
  simp [Marked,code,main,hub,arm,label]

theorem marked_lower (r : Fin k) : Marked code (bottom r) (lower r) := by
  simp [Marked,code,lower,lo,localAt,label,localEdge]

theorem marked_lowerLink (p : Cell k) : Marked code (bridge p 0) (lowerLink p) := by
  simp [Marked,code,lowerLink,lo,ltap,localAt,arm,label,localEdge,along]

theorem marked_upperSide (p : Cell k) : Marked code (bridge p 1) (upperSide p) := by
  simp [Marked,code,upperSide,hi,htip,localAt,label,localEdge]

theorem marked_upperLink (p : Cell k) : Marked code (bridge p 2) (upperLink p) := by
  simp [Marked,code,upperLink,hi,htap,localAt,arm,label,localEdge,along]

theorem packing (k : ℕ) : Packing code anchor (requests k) := by
  refine ⟨?_,requested_anchor⟩
  rintro (i | r | ⟨p,j⟩)
  · exact marked_main i
  · exact marked_lower r
  fin_cases j
  · exact marked_lowerLink p
  · exact marked_upperSide p
  exact marked_upperLink p

theorem unowned_start (k : ℕ) : code (hub k) (stop k) = none ∧
    code (arm (0,true) : Fin (Size k)) (stop k) = none := by
  simp [code,hub,stop,arm,label]

theorem unowned (p : Cell k) :
    code (lo p) (hub k) = none ∧ code (lo (next p)) (ltap p) = none ∧
    code (hi p) (hub k) = none ∧ code (htip p) (htap p) = none := by
  simp [code,lo,ltap,hi,htip,htap,localAt,hub,label,localEdge]

end QGCT.Gap.Cover.Separate.Chain
