module

public import QGCT.Gap.Degree
public import QGCT.Gap.Incidence

/-!
# Gate tests on rows of weight at most two

Normalize the value of every wire at zero to false. A binary
gate passes if every directed separation it introduces on the
tested rows already occurs at one of its parents. Negations
and constants introduce no directed separations after this
normalization.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

abbrev Wire (n : ℕ) := BooleanFunction n

def ground (n : ℕ) : BitString n := fun _ => false
def point (i : Fin n) : BitString n := fun j => decide (j = i)
def line (i j : Fin n) : BitString n := fun u => decide (u = i ∨ u = j)

def rows (c : V → Fin n) (x : BitString n) : Prop :=
  x = ground n ∨ (∃ i, x = point (c i)) ∨ ∃ i j, x = line (c i) (c j)

def source (i : Fin n) : Wire n := fun x => x i
def base (n : ℕ) := univ.image (source (n:=n))

def normalize (x : Wire n) : Wire n := fun s => x s ^^ x (ground n)
def drop (a b : BitString n) (x : Wire n) : Prop := x a = true ∧ x b = false

def Pass (D : BitString n → Prop) (z x y : Wire n) :=
  ∀ a b, D a → D b → drop a b z → drop a b x ∨ drop a b y

def Depends (z x y : Wire n) :=
  ∀ a b, z a ≠ z b → x a ≠ x b ∨ y a ≠ y b

def Stops (z x : Wire n) :=
  ∃ b : Bool, ∀ a c, x a = b → x c = b → z a = z c

structure Step (D : BitString n → Prop) (z x y : Wire n) : Prop where
  low : D (ground n) → z (ground n) = false
  dep : Depends z x y
  valid : Pass D z x y
  left : Stops z x
  right : Stops z y

abbrev Scheme (D : BitString n → Prop) := Net (base n) (Step D)

variable {x y z f : Wire n} {i j : Fin n} {D : BitString n → Prop}
variable {P : Scheme D}

@[simp] theorem normalized (x : Wire n) : normalize x (ground n) = false := by simp [normalize]

@[simp] theorem normalized_input (i : Fin n) : normalize (source i) = source i := by
  funext s
  simp [normalize,source,ground]

theorem injective : Function.Injective (source (n:=n)) := by
  intro i j h
  have := congrFun h (point j)
  simpa [source,point] using this

@[simp] theorem base_card (n : ℕ) : (base n).card = n := by
  simp [base,card_image_of_injective _ injective]

@[simp] theorem mem_base : x ∈ base n ↔ ∃ i, source i = x := by simp [base]

theorem low (hx : x ∈ P.all) (h₀ : D (ground n)) : x (ground n) = false := by
  rcases P.mem_all.mp hx with hi|hg
  · obtain ⟨i,rfl⟩ := mem_base.mp hi
    rfl
  obtain ⟨_,_,_,_,h⟩ := P.valid _ hg
  exact h.low h₀

theorem changes {a b : BitString n} (hi : ∀ j, a j ≠ b j → j = i) :
    P.Origin (source i) (fun u => u a ≠ u b) := by
  constructor
  · intro x hx h
    obtain ⟨j,rfl⟩ := mem_base.mp hx
    exact congrArg source (hi j h)
  intro x hx h
  obtain ⟨u,v,_,he,ht⟩ := P.valid _ hx
  rcases ht.dep _ _ h with h|h
  · exact ⟨u,by simp [he],h⟩
  exact ⟨v,by simp [he],h⟩

theorem directed {a b : BitString n} (ha : D a) (hb : D b)
    (hi : ∀ j, a j = true → b j = false → j = i) :
    P.Origin (source i) (drop a b) := by
  constructor
  · intro x hx h
    obtain ⟨j,rfl⟩ := mem_base.mp hx
    exact congrArg source (hi j h.1 h.2)
  intro x hx h
  obtain ⟨u,v,_,he,ht⟩ := P.valid _ hx
  rcases ht.valid _ _ ha hb h with h|h
  · exact ⟨u,by simp [he],h⟩
  exact ⟨v,by simp [he],h⟩

def AllInputs (f : Wire n) := ∀ i : Fin n, ∃ a b : BitString n,
  f a ≠ f b ∧ ∀ j, a j ≠ b j → j = i

theorem used (ht : P.Trimmed f) (hf : AllInputs f) (hn : f ∉ base n) : P.Used f := by
  refine ⟨ht,?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := mem_base.mp hx
  obtain ⟨a,b,he,hb⟩ := hf i
  let U := P.gates.filter fun u => u a ≠ u b
  obtain ⟨x,hx,hl⟩ := U.exists_min_image P.rank
    ⟨f,mem_filter.mpr ⟨(P.mem_all.mp ht.output).resolve_left hn,he⟩⟩
  obtain ⟨hg,hc⟩ := mem_filter.mp hx
  obtain ⟨v,hv,hm⟩ := (changes (P:=P) hb).gate _ hg hc
  have hi : v ∈ base n := (P.mem_all.mp (P.source hg hv)).resolve_right
    fun ht' => (P.lower hg hv).not_ge (hl _ (mem_filter.mpr ⟨ht',hm⟩))
  exact ⟨x,hg,(changes (P:=P) hb).input _ hi hm ▸ hv⟩

end QGCT.Gap.PairTests
