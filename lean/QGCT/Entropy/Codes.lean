module

public import QGCT.Entropy.Stationary
public import Mathlib.Data.Nat.Log

/-!
# Finite encodings for the price of an observation

A reading with K outputs is described by ceil(log₂ K) bits.
If every fiber has size at most R, the reading and ceil(log₂ R)
extra bits identify its argument. Both facts hold simultaneously
for all subfamilies, with individual observations fixed in advance.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib
open QGCT.Contextual

namespace QGCT.Entropy

variable {Ω γ I : Type*} {β : I → Type*} {d n : ℕ}

theorem card_bits (m : ℕ) : Fintype.card (BitString m) = 2^m := by
  simp [BitString]

def encode (α : Type*) [Fintype α] (m : ℕ) (h : Fintype.card α ≤ 2^m) :
    α ↪ BitString m :=
  Classical.choice (Function.Embedding.nonempty_of_card_le ((card_bits m).symm ▸ h))

def sample (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    BitString (Nat.log 2 (Fintype.card Ω)) ↪ Ω :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [card_bits]
    exact Nat.pow_log_le_self 2 Fintype.card_ne_zero))

/-- The quantities to be approximated can be indexed by sets of readings. -/
def joint (X : (i : I) → Ω → β i) (s : Set I) (x : Ω) : (i : s) → β i :=
  fun i => X i x

def collect (A : I → Pool n) (s : Set I) : Pool n :=
  {f | ∃ i ∈ s, f ∈ A i}

def observations (X : (i : I) → Ω → β i) (y : BitString n → Ω) (i : I) : Pool n :=
  Set.range (fun g : β i → Bool => g ∘ X i ∘ y)

/-- The reading H carries exactly the information in the subfamily s. -/
def Reads (X : (i : I) → Ω → β i) (s : Set I) (H : Ω → γ) : Prop :=
  ∀ a b, H a = H b ↔ joint X s a = joint X s b

theorem post_of_factors {f : BooleanFunction n} {z : BitString n → BitString d}
    (h : ∀ x y, z x = z y → f x = f y) : f ∈ post z := by
  let g : BitString d → Bool := fun v => if h : ∃ x, z x = v then f h.choose else false
  refine ⟨g, funext fun x => ?_⟩
  have he : ∃ u, z u = z x := ⟨x,rfl⟩
  simp only [Function.comp_apply, g, dite_eq_left he]
  exact h _ _ he.choose_spec

variable [Fintype Ω] [DecidableEq γ]

def width (H : Ω → γ) := Nat.clog 2 (Fintype.card (Set.range H))

def code (H : Ω → γ) (a : Ω) : BitString (width H) :=
  encode (Set.range H) _ (Nat.le_pow_clog (by decide : 1 < 2) _) (Set.rangeFactorization H a)

theorem code_eq (H : Ω → γ) {x y} (h : code H x = code H y) : H x = H y := by
  unfold code at h
  exact congrArg Subtype.val (Function.Embedding.injective _ h)

variable {X : (i : I) → Ω → β i} {s : Set I} {H : Ω → γ}

theorem Reads.forward (h : Reads X s H) (y : BitString n → Ω) :
    collect (observations X y) s ⊆ post (code H ∘ y) := by
  rintro _ ⟨i,hi,g,rfl⟩
  apply post_of_factors
  intro a b hab
  exact congrArg g (congrFun ((h _ _).mp (code_eq H hab)) ⟨i,hi⟩)

/-- The fiber bound is only required on nonempty fibers. -/
def FiberBound (H : Ω → γ) (R : ℕ) : Prop :=
  ∀ a, Fintype.card {b // H b = H a} ≤ R

variable {R : ℕ}

theorem FiberBound.indices (h : FiberBound H R) :
    ∃ c : Ω → BitString (Nat.clog 2 R), ∀ x y, H x = H y → c x = c y → x = y := by
  have hf (y : Set.range H) : Fintype.card {a // H a = y.val} ≤ R := by
    rcases y with ⟨_,a,rfl⟩
    exact h a
  let e := fun y : Set.range H => encode {a // H a = y.val} (Nat.clog 2 R)
    ((hf y).trans (Nat.le_pow_clog (by decide : 1 < 2) R))
  refine ⟨fun a => e ⟨H a, a, rfl⟩ ⟨a,rfl⟩, ?_⟩
  have inj (u v : Set.range H) (x : {a // H a = u.val}) (y : {a // H a = v.val})
      (he : u = v) (hc : e u x = e v y) : x.val = y.val := by
    subst v
    exact congrArg Subtype.val ((e u).injective hc)
  intro x y he hc
  exact inj _ _ _ _ (Subtype.ext he) hc

variable [Fintype I] [∀ i, Fintype (β i)]

abbrev Decoder (β : I → Type*) (s : Set I) (R : ℕ) :=
  (Σ i : s, β i) ⊕ Fin (Nat.clog 2 R)

def dataBits (X : (i : I) → Ω → β i) (s : Set I)
    (c : Ω → BitString (Nat.clog 2 R)) (a : Ω) : Decoder β s R → Bool
  | .inl ⟨i,v⟩ => decide (X i a = v)
  | .inr j => c a j

def packed (X : (i : I) → Ω → β i) (s : Set I)
    (c : Ω → BitString (Nat.clog 2 R)) (a : Ω) : BitString (Fintype.card (Decoder β s R)) :=
  dataBits X s c a ∘ (Fintype.equivFin (Decoder β s R)).symm

omit [Fintype Ω] [DecidableEq γ] in
theorem Reads.decode (h : Reads X s H) (c : Ω → BitString (Nat.clog 2 R))
    (hc : ∀ x y, H x = H y → c x = c y → x = y) :
    Function.Injective (packed X s c) := by
  intro a b hab
  have he (j : Decoder β s R) : dataBits X s c a j = dataBits X s c b j := by
    have hx := congrFun hab (Fintype.equivFin (Decoder β s R) j)
    simpa only [packed, Function.comp_apply, Equiv.symm_apply_apply] using hx
  refine hc a b ((h _ _).mpr (funext fun i => ?_)) (funext fun j => he (.inr j))
  have := he (.inl ⟨i,X i b⟩)
  simpa [dataBits, joint] using this

omit [Fintype Ω] in
theorem packed_wires (X : (i : I) → Ω → β i) (s : Set I)
    (c : Ω → BitString (Nat.clog 2 R)) (y : BitString n → Ω) (j) :
    wire (packed X s c ∘ y) j ∈ collect (observations X y) s ∪ Set.range (wire (c ∘ y)) := by
  let a := (Fintype.equivFin (Decoder β s R)).symm j
  change (fun x => dataBits X s c (y x) a) ∈ _
  cases a with
  | inl v =>
    rcases v with ⟨i,v⟩
    exact Or.inl ⟨i,i.property,fun t => decide (t = v), rfl⟩
  | inr k => exact Or.inr ⟨k,rfl⟩

end QGCT.Entropy
