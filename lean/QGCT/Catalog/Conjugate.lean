module

public import QGCT.Catalog.Rotation
public import QGCT.Catalog.Profiles

/-!
# An exact isomorphism obstruction to recovering a fixed singleton price

The isomorphism uses only a permutation of the actual input wires. Thus
the entire diagram of priced pools with inclusion and available gate
moves is preserved by it. The same positional target can have price zero
in one diagram and control ordinary gate complexity in the other.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Auxiliary

open Tail

variable {p q : Price m}

/-- Price diagrams are isomorphic by renaming the physical inputs. -/
def Conjugate (p q : Price m) :=
  ∃ σ : Equiv.Perm (Fin m), ∀ S, q.value (move σ S) = p.value S

theorem move_gate (σ : Equiv.Perm (Fin m)) (S : Pool m)
    (o : Op) (v : Fin (signature.Arity o) → BooleanFunction m) :
    move σ (insert (applyGate o v) S) =
      insert (applyGate o (fun i => rename σ (v i))) (move σ S) :=
  move_insert _ _ _

theorem move_arguments (σ : Equiv.Perm (Fin m)) (S : Pool m)
    (o : Op) (v : Fin (signature.Arity o) → BooleanFunction m) (hv : ∀ i, v i ∈ S) :
    ∀ i, rename σ (v i) ∈ move σ S :=
  fun i => ⟨_,hv i,rfl⟩

theorem move_size (σ : Equiv.Perm (Fin m)) (S : Pool m) :
    (move σ S).ncard = S.ncard :=
  Set.ncard_image_of_injective S ((show Function.LeftInverse (rename σ.symm) (rename σ)
    from inverse σ).injective)

/-- Every joint count based on pool size and price is identical. -/
theorem Conjugate.distribution (h : Conjugate p q) (D : ℕ → ℕ → Prop) :
    Fintype.card {S : Pool m // D S.ncard (p.value S)} =
      Fintype.card {S : Pool m // D S.ncard (q.value S)} := by
  obtain ⟨σ,hσ⟩ := h
  refine Fintype.card_congr
    { toFun := fun S => ⟨move σ S.val,by rw [move_size,hσ]; exact S.property⟩
      invFun := fun S => ⟨move σ.symm S.val,by
        rw [move_size,← hσ]
        simpa only [show move σ (move σ.symm S.val) = S.val from move_inverse σ.symm _]
          using S.property⟩
      left_inv := fun S => Subtype.ext (move_inverse σ S.val)
      right_inv := fun S => Subtype.ext (move_inverse σ.symm S.val) }

theorem Conjugate.symm (h : Conjugate p q) : Conjugate q p := by
  obtain ⟨σ,hσ⟩ := h
  refine ⟨σ.symm,fun S => ?_⟩
  rw [← hσ,show move σ (move σ.symm S) = S from move_inverse σ.symm _]

theorem Conjugate.menu (h : Conjugate p q) (ht : AtMost p r k) :
    AtMost q r k := by
  obtain ⟨σ,hσ⟩ := h
  obtain ⟨U,hU⟩ := ht
  refine ⟨fun i => move σ (U i),fun S => ?_⟩
  have he : move σ (move σ.symm S) = S := move_inverse σ.symm _
  have hu := hU (move σ.symm S)
  rw [← hσ,he] at hu
  rw [hu]
  exact exists_congr fun i => by
    have hx := move_subset σ (S := move σ.symm S) (T := U i)
    rw [he] at hx
    exact hx.symm

/-- Equality of all feasible binary widths at every cap, including the low layers. -/
theorem Conjugate.fits (h : Conjugate p q) (R b : ℕ) :
    Fits p R b ↔ Fits q R b :=
  ⟨fun hp a => h.menu (hp a),fun hq a => h.symm.menu (hq a)⟩

theorem Conjugate.tail (h : Conjugate p q) : Conjugate (extend p) (extend q) := by
  obtain ⟨σ,hσ⟩ := h
  exact ⟨σ,fun S => by rw [pointwise,pointwise,cost_move,hσ]⟩

theorem Conjugate.family {p q : Prices} (h : Conjugate (p m) (q m)) :
    Conjugate (Tail.family p m) (Tail.family q m) := by
  unfold Tail.family
  split
  · exact h.tail
  exact h

theorem renamed (f : BooleanFunction m) (σ : Equiv.Perm (Fin m)) :
    Conjugate (price f) (price (rename σ f)) := ⟨σ,price_move σ f⟩

/-- The common high tests and even the full price diagrams up to input
renaming leave a large ambiguity in any fixed singleton. -/
theorem fixed_function (hm : 14 ≤ m) (f : BooleanFunction m) :
    ∃ p q : Price m, CommonAt p ∧ CommonAt q ∧ Conjugate p q ∧
      p.value {f} = 0 ∧ complexity interpretation (single f) ≤ m * q.value {f} + overhead m := by
  obtain ⟨σ,hσ⟩ := some_renaming f
  refine ⟨extend (price f),extend (price (rename σ f)),common_extend hm _,
    common_extend hm _,(renamed f σ).tail,?_,?_⟩
  · rw [singleton hm,price_zero]
  rw [singleton hm]
  exact hσ

/-- An input-renaming invariant lower bound for the price of a fixed
target must vanish on a price that controls the ordinary circuit cost. -/
theorem invariant_bound (hm : 14 ≤ m) (f : BooleanFunction m) (F : Price m → ℕ)
    (hi : ∀ p q, Conjugate p q → F p = F q)
    (hs : ∀ p, CommonAt p → F p ≤ p.value {f}) :
    ∃ q : Price m, CommonAt q ∧ F q = 0 ∧
      complexity interpretation (single f) ≤ m * q.value {f} + overhead m := by
  obtain ⟨p,q,hp,hq,hc,hz,hf⟩ := fixed_function hm f
  exact ⟨q,hq,(hi p q hc).symm.trans (Nat.eq_zero_of_le_zero
    ((hs p hp).trans hz.le)),hf⟩

end Auxiliary

end QGCT.Catalog
