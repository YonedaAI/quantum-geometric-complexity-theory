module

public import QGCT.Gap.ExactOrSigned
public import QGCT.Gap.ExactOrTokens

/-!
# Trimming a raw DAG without new polarity costs

The seven distinguished coordinates stay unshifted.
Both endpoint signs and the raw gate witnesses survive
trimming to a single requested output.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.ExactOr

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open Certificate
open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z u v w : Wire n}
  {A : Book n} {G : Finset (Wire n)} {ρ σ : Slice n r}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {hg : g (ground r) = false}
  {R : BitString r → Prop} {a b : BitString r} {p q : Row} {i j l : Vertex}

variable {Q : Program signature r m} {Q' : Program signature r k}
  {W : Finset (Wire r)} {d c : ℕ} {F : Bool → Bool → Bool}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

theorem Drawing.actual (T : Drawing A) : Actual T.scheme A := by
  intro z hz
  obtain ⟨x,y,hn,he,h⟩ := T.valid z hz
  exact ⟨x,y,hn,he,h.2⟩

theorem joined_nonbase (e : Vertex ⊕ Fin r ≃ Fin n) (hg : g (ground r) = false) :
    joined e g ∉ base n := by
  intro h
  obtain ⟨i,hi⟩ := mem_base.mp h
  have hu (j : Vertex) : i = e (.inl j) := by
    obtain ⟨a,b,ha,hb⟩ := (joined_shows e hg).witness j
    rw [← hi] at hb
    exact ha i hb
  exact (by decide : (0 : Vertex) ≠ 1) (Sum.inl.inj (e.injective ((hu 0).symm.trans (hu 1))))

theorem Book.usesBlock (hs : Actual P A)
    (hp : ∀ i, source i ∘ shift A.offset ∈ A)
    (ha : A.offset = install e (ground 7) b) : UsesBlock P A e := by
  have he (i : Vertex) : source (e (.inl i)) ∘ shift A.offset = source (e (.inl i)) := by
    funext s
    simp [source,shift,ground,ha]
  refine ⟨hs,fun i => he i ▸ hp (e (.inl i)),?_⟩
  intro i
  exact (congrArg A.tag (he i).symm).trans (A.tag_primary _)
end QGCT.Gap.PairTests.Isolation.ExactOr
