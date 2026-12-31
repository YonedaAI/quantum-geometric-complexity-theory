module

public import QGCT.Quantum.PairedPanels
public import QGCT.Quantum.ResidualCharge

/-!
# Fresh addresses for arbitrary bounded supports

If fresh supports are blocked by a bounded set of vertices,
one of those vertices occurs in many supports. Keep only its
occurrences and delete it from each support. The induction takes
at most the maximum number of support vertices.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open Equiv.Perm

variable {m k t : ℕ} {J : Type} {D X W B : Finset (Fin m)} {p a b u w v q d : Fin m}
    {R : Finset (Arc m)} {L S : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool}
    {U : Fin (m*m) → Finset (Fin m)} {z : BitString (m*m)}
    {A : Device D X p R S read}

open scoped Classical

/-- Maximum pool size that need not supply a further fresh edge. -/
def count (k : ℕ) : ℕ → ℕ
  | 0 => 2*k
  | t+1 => 2*k+k*count k t

def Offers (L : Finset (Fin (m*m))) (U : Fin (m*m) → Finset (Fin m))
    (B : Finset (Fin m)) (k : ℕ) :=
  ∀ D : Finset (Fin m), D.card ≤ k →
    ∃ u w : Fin m, u ∉ D ∧ w ∉ D ∧ u ≠ w ∧ edge u w ∈ L ∧
      ∀ a ∈ U (edge u w), a ∈ D → a ∈ B

private theorem plentiful (hl : L ⊆ arcInputs m) (hb : count k (t+1)*m < L.card)
    (hn : ¬ Offers L U ∅ k) : ∃ a, count k t*m < (L.filter fun i => a ∈ U i).card := by
  unfold Offers at hn
  obtain ⟨D,hd,hn⟩ := not_forall.mp hn |>.imp fun _ h => Classical.not_imp.mp h
  by_contra! hp
  let F (a : Fin m) := L.filter fun i => a ∈ U i
  have hc : (D.biUnion F).card ≤ k * (count k t*m) :=
    (Scope.Masking.Anchors.union_cost (fun a _ => hp a)).trans (Nat.mul_le_mul_right _ hd)
  have hm : 2*D.card*m < (L \ D.biUnion F).card := by
    have h₁ : L.card ≤ (L \ D.biUnion F).card + (D.biUnion F).card := card_le_card_sdiff_add_card
    have h₂ := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hd)
    rw [count,add_mul,mul_assoc k] at hb
    omega
  obtain ⟨u,w,hu,hw,ne,he⟩ := Access.fresh_arc (sdiff_subset.trans hl) hm
  obtain ⟨he,hq⟩ := mem_sdiff.mp he
  exact hn ⟨u,w,hu,hw,ne,he,fun a ha hD =>
    (hq (mem_biUnion.mpr ⟨a,hD,mem_filter.mpr ⟨he,ha⟩⟩)).elim⟩

/-- A bounded exceptional vertex set suffices even for arbitrary
multiplicity of a guard bit or a guard endpoint among the candidates. -/
theorem supply (hl : L ⊆ arcInputs m) (hs : ∀ i ∈ L, (U i).card ≤ t)
    (hb : count k t*m < L.card) : ∃ B, B.card ≤ t ∧ Offers L U B k := by
  induction t generalizing L U with
  | zero =>
    refine ⟨∅,le_rfl,?_⟩
    intro D hd
    obtain ⟨u,w,hu,hw,ne,he⟩ := Access.fresh_arc hl
      (lt_of_le_of_lt (Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hd)) hb)
    refine ⟨u,w,hu,hw,ne,he,?_⟩
    exact fun a ha => ((card_pos.mpr ⟨a,ha⟩).not_ge (hs _ he)).elim
  | succ t ih =>
    by_cases hn : Offers L U ∅ k
    · exact ⟨∅,by simp,hn⟩
    obtain ⟨a,ha⟩ := plentiful hl hb hn
    let F := L.filter fun i => a ∈ U i
    have hu (i) (hi : i ∈ F) : ((U i).erase a).card ≤ t := by
      obtain ⟨hi,h⟩ := mem_filter.mp hi
      rw [card_erase_of_mem h]
      have := hs _ hi
      omega
    obtain ⟨B,hB,hq⟩ := ih (U:=fun i => (U i).erase a) ((filter_subset _ _).trans hl) hu ha
    refine ⟨insert a B,(card_insert_le _ _).trans (Nat.add_le_add_right hB 1),?_⟩
    intro D hd
    obtain ⟨u,w,h₁,h₂,ne,he,hf⟩ := hq D hd
    refine ⟨u,w,h₁,h₂,ne,(mem_filter.mp he).1,?_⟩
    intro r hr hD
    by_cases h : r = a
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert_of_mem (hf _ (mem_erase.mpr ⟨h,hr⟩) hD)

end QGCT.Quantum.Residual
