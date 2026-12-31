module

public import QGCT.Masking.QuerySignalPlaceLaw

/-!
# Zero restrictions and exact one-copy substitutions for both resources
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

variable {β γ δ : ℝ}

variable {P : Chart n m} {q : ℕ}

open Noise (weight failures shift_assoc)

variable {e : ℕ → ℝ}

variable {E₀ E₁ : Gauge}

open Noise (oneBit)

variable {V₀ : ℕ → ℝ}

open Cslib.Circuits

def Wiring (φ : BitString n → BitString j) :=
  ∀ i, (∀ x, φ x i = false) ∨ ∃ k, ∀ x, φ x i = x k

theorem Wiring.cost {φ : BitString n → BitString j} (h : Wiring φ) :
    poolCost (coordinates φ) ≤ 1 := by
  have hx : coordinates φ ⊆ {emptyTable n} ∪ inputs n := by
    rintro _ ⟨i,rfl⟩
    rcases h i with ht|⟨k,hk⟩
    · exact Set.mem_union_left _ (funext ht)
    exact Set.mem_union_right _ ⟨k,(funext hk).symm⟩
  have hu : poolCost (inputs n) = 0 := (optimalPrice n).free
  exact ((optimalPrice n).mono hx).trans ((synthesis_cost
    (Synthesis.const (s:=inputs n) false)).trans (by rw [hu]))

theorem Wiring.gate {φ : BitString n → BitString j} (h : Wiring φ) (u : BooleanFunction j) :
    size (u ∘ φ) ≤ size u + 1 :=
  (Interpolation.project_size φ u).trans ((Nat.add_le_add_right h.cost _).trans_eq (Nat.add_comm ..))

theorem Wiring.price {φ : BitString n → BitString j} (h : Wiring φ) (u : BooleanFunction j) :
    batchSize (u ∘ φ) ≤ batchSize u + 1 := by
  apply Nat.ceil_le.mpr
  apply (maximum_singleton φ u).trans
  rw [Nat.cast_add,add_comm (batchSize u:ℝ)]
  exact add_le_add ((maximum_cost _).trans (Nat.cast_le.mpr h.cost)) (Nat.le_ceil _)

structure Template (n j : ℕ) where
  base : BooleanFunction n
  mask : BooleanFunction n
  read : BitString n → BitString j
  embed : BitString j → BitString n
  read_wire : Wiring read
  embed_wire : Wiring embed
  section_id : ∀ y, read (embed y) = y
  active : ∀ y, mask (embed y) = true
  zero : ∀ y, base (embed y) = false

variable (J : Template n j)

def Template.write (u : BooleanFunction j) : BooleanFunction n :=
  fun x => J.base x ^^ (J.mask x && u (J.read x))

theorem Template.write_zero : J.write (emptyTable j) = J.base := by
  funext x
  simp [write,emptyTable]

theorem Template.recover (u : BooleanFunction j) : J.write u ∘ J.embed = u := by
  funext y
  simp [write,J.section_id,J.active,J.zero]

theorem Template.injective : Function.Injective J.write := by
  intro u v he
  exact (J.recover u).symm.trans ((congrArg (· ∘ J.embed) he).trans (J.recover v))

theorem Template.restrict_edits (u : BooleanFunction j) (f : BooleanFunction n) :
    Noise.edits (f ∘ J.embed) u ≤ Noise.edits f (J.write u) := by
  unfold Noise.edits
  apply card_le_card_of_injOn J.embed _ ((Function.LeftInverse.injective J.section_id).injOn)
  intro y hy
  rw [mem_coe,mem_filter,show J.write u (J.embed y) = u y from congrFun (J.recover u) y]
  exact ⟨mem_univ _,(mem_filter.mp hy).2⟩

theorem Template.lower (u : BooleanFunction j) :
    size u ≤ size (J.write u) + 1 ∧ batchSize u ≤ batchSize (J.write u) + 1 := by
  have ht := J.embed_wire.gate (J.write u)
  have hp := J.embed_wire.price (J.write u)
  rw [J.recover] at ht hp
  exact ⟨ht,hp⟩

theorem and_price (f g : BooleanFunction n) :
    Batch.maximumPrice {fun x => f x && g x} ≤
      Batch.maximumPrice {f} + Batch.maximumPrice {g} + 1 := by
  let u : Fin 2 → BooleanFunction n := ![f,g]
  let φ : BitString n → BitString 2 := fun x i => u i x
  let op : BooleanFunction 2 := fun x => x 0 && x 1
  have hh : size op ≤ 1 :=
    ((Synthesis.of_mem (s := inputs 2) ⟨0,rfl⟩).and (Synthesis.of_mem ⟨1,rfl⟩)).complexity_le
  apply (maximum_singleton φ op).trans
  apply add_le_add
  · change Batch.maximumPrice (Set.range u) ≤ _
    simpa [Fin.sum_univ_two,u] using maximum_range u
  exact (maximum_complexity op).trans (by exact_mod_cast hh)

theorem Template.upper (u : BooleanFunction j) :
    size (J.write u) ≤ size u + size J.base + size J.mask + 6 ∧
    batchSize (J.write u) ≤ batchSize u + size J.base + size J.mask + 6 := by
  have hg := J.read_wire.gate u
  let v := fun x => J.mask x && (u ∘ J.read) x
  have hv : size v ≤ size J.mask + size (u ∘ J.read) + 1 :=
    Boolean.complexity_and_le _ _
  constructor
  · exact (Boolean.complexity_xor_le J.base v).trans
      (by change size J.base + size v + 4 ≤ _;omega)
  apply Nat.ceil_le.mpr
  apply (Noise.combine_price J.base v).trans
  have ht : Batch.maximumPrice {u ∘ J.read} ≤ ((batchSize u+1:ℕ):ℝ) :=
    Nat.ceil_le.mp (J.read_wire.price u)
  have hp : Batch.maximumPrice {v} ≤ Batch.maximumPrice {J.mask} +
      Batch.maximumPrice {u ∘ J.read} + 1 := and_price _ _
  have h₁ : Batch.maximumPrice {J.base} ≤ size J.base := maximum_complexity _
  have h₂ : Batch.maximumPrice {J.mask} ≤ size J.mask := maximum_complexity _
  push_cast at ht ⊢
  linarith only [ht,hp,h₁,h₂]

end Coherent.Quotients.Fusion

end QGCT.Masking
