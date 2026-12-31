module

public import QGCT.Entropy.Codes

/-!
# Conditional price of a balanced reading

Decoder costs depend only on the finite experiment, independently of
the input size of the price. No circuit-size claim for these decoders
as a function of the size of the experiment is needed.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Finset
open QGCT.Contextual

namespace QGCT.Entropy

variable {n d m b : ℕ} {p : SubmodPrice n b} {Ω γ I : Type*} {β : I → Type*}

def overhead (m : ℕ) := poolCost (n := m) Set.univ

theorem gain_decoded (p : SubmodPrice n b) (T A B : Pool n)
    (z : BitString n → BitString m) (hw : ∀ i, wire z i ∈ A) (hb : B ⊆ post z) :
    p.gain T B ≤ p.gain T A + overhead m * b := by
  apply le_trans (p.gain_mono T (hb.trans (show post z ⊆ A ∪ post z from Set.subset_union_right)))
  rw [p.gain_chain]
  exact Nat.add_le_add_left (p.post_bound _ z (fun i => Or.inr (hw i))) _

theorem Cube.chunks (C : Cube p d) (g : BitString d → BitString m) :
    p.gain C.background (Set.range (wire (g ∘ C.read))) ≤ m * C.scale := by
  have h := p.gain_wires C.background (wire (g ∘ C.read)) univ (r := C.scale)
    (fun i _ => C.cheap _ ⟨fun y => g y i,rfl⟩)
  simpa only [coe_univ, Set.image_univ, card_univ, Fintype.card_fin] using h

variable [Fintype Ω] [DecidableEq γ] {X : (i : I) → Ω → β i} {s : Set I} {H : Ω → γ}

theorem Reads.upper (h : Reads X s H) (C : Cube p d) (w : BitString d ↪ Ω) :
    p.gain C.background (collect (observations X (w ∘ C.read)) s) ≤
      width H * C.scale + overhead (width H) * b := by
  let z := code H ∘ w ∘ C.read
  exact (gain_decoded p C.background (Set.range (wire z)) _ z (fun i => Set.mem_range_self i)
    (h.forward _)).trans (Nat.add_le_add_right (C.chunks (code H ∘ w)) _)

variable [Fintype I] [∀ i, Fintype (β i)]

theorem Reads.lower (h : Reads X s H) (C : Cube p d) (w : BitString d ↪ Ω)
    {R : ℕ} (hR : FiberBound H R) :
    d * C.scale ≤ p.gain C.background (collect (observations X (w ∘ C.read)) s) +
      Nat.clog 2 R * C.scale + overhead (Fintype.card (Decoder β s R)) * b + C.scale := by
  obtain ⟨c,hc⟩ := hR.indices
  let y := w ∘ C.read
  let A := collect (observations X y) s
  let D := Set.range (wire (c ∘ y))
  have hsub : Set.range (wire C.read) ⊆ post (packed X s c ∘ y) := by
    rintro _ ⟨i,rfl⟩
    apply post_of_factors
    intro x z hx
    exact congrFun (w.injective (h.decode c hc hx)) i
  have hx := gain_decoded p C.background (A ∪ D) _ _ (packed_wires X s c y) hsub
  have hu := (p.gain_union C.background A D).trans (Nat.add_le_add_left (C.chunks (c ∘ w)) _)
  exact C.large.trans (Nat.add_le_add_right (hx.trans (Nat.add_le_add_right hu _)) _)

/-- The cardinality label is the same for every element in the image. -/
def Balanced (H : Ω → γ) : Prop := ∀ x,
  Fintype.card (Set.range H) * Fintype.card {y // H y = H x} = Fintype.card Ω

def residual (H : Ω → γ) := Fintype.card Ω / Fintype.card (Set.range H)

variable [Nonempty Ω]

theorem range_pos (H : Ω → γ) : 0 < Fintype.card (Set.range H) := by
  obtain ⟨a⟩ : Nonempty Ω := inferInstance
  exact Fintype.card_pos_iff.mpr ⟨⟨_,a,rfl⟩⟩

theorem Balanced.index_card (h : Balanced H) (x : Ω) :
    Fintype.card {y // H y = H x} = residual H := by
  unfold residual
  conv_rhs => lhs; rw [← h x]
  exact (Nat.mul_div_cancel_left _ (range_pos H)).symm

theorem Balanced.bound (h : Balanced H) : FiberBound H (residual H) :=
  fun x => (h.index_card x).le

theorem Balanced.mul (h : Balanced H) :
    Fintype.card (Set.range H) * residual H = Fintype.card Ω := by
  obtain ⟨x⟩ : Nonempty Ω := inferInstance
  rw [← h.index_card x, h x]

def decoderBound (β : I → Type*) [∀ i, Fintype (β i)] (s : Set I) (H : Ω → γ) :=
  overhead (width H) + overhead (Fintype.card (Decoder β s (residual H)))

end QGCT.Entropy
