module

public import QGCT.Locality.Mask

/-!
# Composition and XOR bounds for Boolean programs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Locality

variable {n m k : ℕ}

def gates (n : ℕ) : Fee n where
  value S := (optimalPrice n).value S
  mono _ _ h := Nat.cast_le.mpr ((optimalPrice n).mono h)
  step S o v hv := by exact_mod_cast (optimalPrice n).step S o v hv

theorem size_plus (f g : BooleanFunction n) :
    size (plus f g) ≤ size f + size g + 4 := by
  let S := insert g (insert f (inputs n))
  let P := gates n
  have hu : inputs n ⊆ insert f (inputs n) := Set.subset_insert _ _
  have hv : insert f (inputs n) ⊆ S := Set.subset_insert _ _
  have hg : P.value (inputs n) = 0 := by simp [P,gates,(optimalPrice n).free]
  have hp : P.value {plus f g} = size (plus f g) := by simp [P,gates,optimalPrice_singleton,size]
  have h₁ := P.extend (Set.Subset.refl (inputs n)) f
  have h₂ : P.value S ≤ P.value (insert f (inputs n)) + size g := P.extend hu g
  have h₃ := P.pair (hu.trans hv) (f := f) (u := g)
    (hv (Set.mem_insert _ _)) (Set.mem_insert _ _)
  have h₄ : P.value {plus f g} ≤ P.value (insert (plus f g) S) :=
    P.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have he : (size (plus f g):ℝ) ≤ size f + (size g:ℝ) + 4 := by linarith
  exact_mod_cast he

theorem size_comp (H : BitString n → BitString m) (f : BooleanFunction m) :
    size (f ∘ H) ≤ complexity interpretation H + size f :=
  complexity_comp_le H (single f)

namespace Code

def lookup (H : BitString n → BitString m) : Code n where
  words := Set.range fun f : BooleanFunction m => f ∘ H
  zero := ⟨fun _ => false,rfl⟩
  closed := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨plus f g,rfl⟩

def pull (H : BitString n → BitString m) (C : Code m) : Code n where
  words := (fun f => f ∘ H) '' C.words
  zero := ⟨_,C.zero,rfl⟩
  closed := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨plus f g,C.closed hf hg,rfl⟩

def add (C D : Code n) : Code n where
  words := {w | ∃ u ∈ C.words, ∃ v ∈ D.words, plus u v = w}
  zero := ⟨_,C.zero,_,D.zero,rfl⟩
  closed := by
    rintro _ _ ⟨u,hu,v,hv,rfl⟩ ⟨w,hw,t,ht,rfl⟩
    refine ⟨_,C.closed hu hw,_,D.closed hv ht,?_⟩
    funext x
    simp only [plus]
    cases u x <;> cases v x <;> cases w x <;> cases t x <;> rfl

variable {C D : Code n} {a b : ℕ}

theorem Cheap.add (hc : C.Cheap a) (hd : D.Cheap b) :
    (C.add D).Cheap (a+b+4) := by
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact (size_plus _ _).trans (Nat.add_le_add_right (Nat.add_le_add (hc _ hu) (hd _ hv)) _)

theorem Cheap.pull {V : Code m} (hv : V.Cheap b) (H : BitString n → BitString m) :
    (Code.pull H V).Cheap (complexity interpretation H + b) := by
  rintro _ ⟨f,hf,rfl⟩
  exact (size_comp _ _).trans (Nat.add_le_add_left (hv _ hf) _)

theorem cheap_lookup (H : BitString n → BitString m) (hb : ∀ f : BooleanFunction m, size f ≤ b) :
    (lookup H).Cheap (complexity interpretation H + b) := by
  rintro _ ⟨f,rfl⟩
  exact (size_comp _ _).trans (Nat.add_le_add_left (hb _) _)

end Code

end QGCT.Locality
