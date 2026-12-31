module

public import QGCT.Gap.ExactOrDrawing

/-!
# A binary drawing with an inversion budget

Only an actual unary NOT pays for merging opposite
polarities. In particular a pair of independent binary
vertices computing complementary signals remains usable.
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

variable {S : Pool n} {t : Program signature n k}

def tokens (a : BitString n) : {k : ℕ} → Program signature n k → Finset (Wire n)
  | _, .empty => ∅
  | _, .gate p l =>
    let v := fun i => p.wireFunction interpretation (l.wires i) ∘ shift a
    if notCost l.op = 1 then insert (normalize (applyGate l.op v)) (tokens a p)
    else tokens a p

theorem tokens_le (a : BitString n) (p : Program signature n k) :
    (tokens a p).card ≤ p.cost notCost := by
  induction p with
  | empty => simp [tokens]
  | gate p l ih =>
    rw [tokens,Program.cost_gate]
    dsimp only
    split
    · rename_i h
      rw [h]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ih)
    omega

theorem Book.tag_token (ht : normalize x ∈ A.tokens) :
    A.tag x = normalize x := by
  funext s
  rw [Book.tag,Book.twist,ite_eq_left ht]
  rfl

theorem Made.gate (h : Made A S c) (o : Op) (v : Fin (signature.Arity o) → Wire n)
    (hv : ∀ i, v i ∈ S) (ha : ∀ i, v i ∈ A)
    (ho : applyGate o v ∈ A) (ht : notCost o = 1 → normalize (applyGate o v) ∈ A.tokens) :
    Made A (insert (applyGate o v) S) (c + bcost o) := by
  cases o with
  | and => exact h.binary (F:=Bool.and) (Or.inl rfl) (hv 0) (hv 1) (ha 0) (ha 1) ho
  | or => exact h.binary (F:=Bool.or) (Or.inr rfl) (hv 0) (hv 1) (ha 0) (ha 1) ho
  | const b =>
    obtain ⟨P,hp,hc⟩ := h
    refine ⟨P,fun f hf => ?_,hc⟩
    rcases Set.mem_insert_iff.mp hf with rfl|hf
    · exact Or.inl ⟨b,rfl⟩
    exact hp _ hf
  | not =>
    obtain ⟨P,hp,hc⟩ := h
    refine ⟨P,fun f hf => ?_,hc⟩
    rcases Set.mem_insert_iff.mp hf with rfl|hf
    · have he : normalize (applyGate Op.not v) = normalize (v 0) := by
        funext a
        change ((!v 0 a) ^^ (!v 0 (ground n))) = (v 0 a ^^ v 0 (ground n))
        simp
      have hu := ht rfl
      rw [Book.tag_token hu,he,← Book.tag_token (he ▸ hu : normalize (v 0) ∈ A.tokens)]
      rcases hp _ (hv 0) with ⟨b,hb⟩|hv
      · left
        refine ⟨!b,?_⟩
        funext s
        change (!v 0 s) = !b
        rw [hb]
      exact Or.inr hv
    exact hp _ hf

theorem made (h : palette A.offset t ⊆ A.raw) (ht : tokens A.offset t ⊆ A.tokens) :
    Made A ↑(palette A.offset t) (t.cost bcost) := by
  induction t with
  | empty =>
    refine ⟨Net.empty _ _,?_,by simp [Net.empty]⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    right
    rw [A.tag_primary]
    exact Net.inp _ (mem_base.mpr ⟨i,rfl⟩)
  | gate p l ih =>
    let v := fun i => p.wireFunction interpretation (l.wires i) ∘ shift A.offset
    change insert (applyGate l.op v) (palette A.offset p) ⊆ A.raw at h
    change (if notCost l.op = 1 then insert (normalize (applyGate l.op v)) (tokens A.offset p)
      else tokens A.offset p) ⊆ A.tokens at ht
    have hs : palette A.offset p ⊆ A.raw := (subset_insert _ _).trans h
    have hv (i) : v i ∈ palette A.offset p := in_palette _ ⟨l.wires i,rfl⟩
    have hb : tokens A.offset p ⊆ A.tokens := by
      split at ht
      · exact (subset_insert _ _).trans ht
      exact ht
    rw [palette,coe_insert,Program.cost_gate]
    refine (ih hs hb).gate l.op v hv (fun i => hs (hv i)) (h (mem_insert_self _ _)) ?_
    intro h
    rw [ite_eq_left h] at ht
    exact ht (mem_insert_self _ _)
end QGCT.Gap.PairTests.Isolation.ExactOr
