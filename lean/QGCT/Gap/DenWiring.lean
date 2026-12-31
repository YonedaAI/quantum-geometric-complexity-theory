module

public import QGCT.Gap.DenAnchors

/-!
# A chain of constraints forcing successive halvings

At the optimum a designated triangle has N available helper
occurrences split among its three sides. A central triangle
represents a variable and its complement. Each link of the
chain compares three such variables with a common sum N,
using separate triangles for the two directions.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Chain

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {A F G : Family n} {T : Triple n} {D : Pair n} {w : Triple n → ℕ}



abbrev Size (k : ℕ) := 17*k+4
abbrev Arm (k : ℕ) := Fin (k+1) × Bool
abbrev Cell (k : ℕ) := Fin k × Fin 3
abbrev Vertex (k : ℕ) := Bool ⊕ Arm k ⊕ Cell k × Fin 5
abbrev Index (k : ℕ) := Fin (k+1) ⊕ Fin k ⊕ Cell k × Fin 3
abbrev Extra (k : ℕ) := Unit ⊕ Fin k ⊕ Cell k × Fin 4

def encode (k : ℕ) : Vertex k ≃ Fin (Size k) :=
  Fintype.equivFinOfCardEq (by simp [Vertex,Arm,Cell,Size]; ring)

theorem index_size (k : ℕ) : Fintype.card (Index k) = 11*k+1 := by
  simp [Index,Cell]; ring

theorem extra_size (k : ℕ) : Fintype.card (Extra k) = 13*k+1 := by
  simp [Extra,Cell]; ring

def next (p : Cell k) : Cell k := (p.1,p.2+1)

@[simp] theorem next_ne (p : Cell k) : next p ≠ p := by
  intro h
  have := congrArg Prod.snd h
  exact (by decide : ∀ i : Fin 3, i+1 ≠ i) p.2 this

@[simp] theorem ne_next (p : Cell k) : p ≠ next p := (next_ne p).symm

@[simp] theorem twice_ne (p : Cell k) : next (next p) ≠ p := by
  intro h
  have := congrArg Prod.snd h
  exact (by decide : ∀ i : Fin 3, i+1+1 ≠ i) p.2 this

def rail (p : Cell k) : Arm k :=
  if p.2 = 2 then (p.1.castSucc,false) else (p.1.succ,true)

def opposite (r : Arm k) : Arm k := (r.1,!r.2)

def hub (k : ℕ) := encode k (.inl false)
def stop (k : ℕ) := encode k (.inl true)
def arm (r : Arm k) := encode k (.inr (.inl r))
def localAt (p : Cell k) (j : Fin 5) := encode k (.inr (.inr (p,j)))

abbrev lo (p : Cell k) := localAt p 0
abbrev ltap (p : Cell k) := localAt p 1
abbrev hi (p : Cell k) := localAt p 2
abbrev htip (p : Cell k) := localAt p 3
abbrev htap (p : Cell k) := localAt p 4

def main (i : Fin (k+1)) : Face (Size k) :=
  ⟨hub k,arm (i,true),arm (i,false),by simp [hub,arm],by simp [hub,arm],by simp [arm]⟩

def lower (r : Fin k) : Face (Size k) :=
  ⟨lo (r,0),lo (r,1),lo (r,2),by simp [lo,localAt],by simp [lo,localAt],by simp [lo,localAt]⟩

def lowerLink (p : Cell k) : Face (Size k) :=
  ⟨lo p,ltap p,arm (opposite (rail p)),by simp [lo,ltap,localAt],
    by simp [lo,localAt,arm],by simp [ltap,localAt,arm]⟩

def upperSide (p : Cell k) : Face (Size k) :=
  ⟨hi p,hi (next p),htip p,by simp [hi,localAt],by simp [hi,htip,localAt],
    by simp [hi,htip,localAt]⟩

def upperLink (p : Cell k) : Face (Size k) :=
  ⟨hi p,htap p,arm (rail p),by simp [hi,htap,localAt],
    by simp [hi,localAt,arm],by simp [htap,localAt,arm]⟩

def anchor : Index k → Face (Size k)
  | .inl i => main i
  | .inr (.inl r) => lower r
  | .inr (.inr (p,j)) => if j = 0 then lowerLink p else if j = 1 then upperSide p else upperLink p

def start (k : ℕ) : Face (Size k) :=
  ⟨hub k,arm (0,true),stop k,by simp [hub,arm],by simp [hub,stop],by simp [arm,stop]⟩

def upper (r : Fin k) : Face (Size k) :=
  ⟨hi (r,0),hi (r,1),hi (r,2),by simp [hi,localAt],by simp [hi,localAt],by simp [hi,localAt]⟩

def lowerFirst (p : Cell k) : Face (Size k) :=
  ⟨lo p,arm (opposite (rail p)),hub k,by simp [lo,localAt,arm],
    by simp [lo,localAt,hub],by simp [hub,arm]⟩

def lowerLast (p : Cell k) : Face (Size k) :=
  ⟨lo p,lo (next p),ltap p,by simp [lo,localAt],by simp [lo,ltap,localAt],
    by simp [lo,ltap,localAt]⟩

def upperFirst (p : Cell k) : Face (Size k) :=
  ⟨hi p,arm (rail p),hub k,by simp [hi,localAt,arm],
    by simp [hi,localAt,hub],by simp [hub,arm]⟩

def upperLast (p : Cell k) : Face (Size k) :=
  ⟨hi p,htip p,htap p,by simp [hi,htip,localAt],
    by simp [hi,localAt,htap],by simp [htip,htap,localAt]⟩

def extra : Extra k → Face (Size k)
  | .inl _ => start k
  | .inr (.inl r) => upper r
  | .inr (.inr (p,j)) => if j = 0 then lowerFirst p else if j = 1 then lowerLast p
    else if j = 2 then upperFirst p else upperLast p

def requests (k : ℕ) : Family (Size k) :=
  (univ.image fun i : Index k => (anchor i).triple) ∪
    (univ.image fun i : Extra k => (extra i).triple)

theorem request_size (k : ℕ) : (requests k).card ≤ 24*k+2 := by
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_univ,card_univ,index_size,extra_size]
  omega

theorem requested_anchor (i : Index k) : (anchor i).triple ∈ requests k :=
  mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

theorem requested_extra (i : Extra k) : (extra i).triple ∈ requests k :=
  mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

end QGCT.Gap.Cover.Separate.Chain
