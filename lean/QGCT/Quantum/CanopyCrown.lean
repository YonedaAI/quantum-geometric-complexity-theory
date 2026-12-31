module

public import QGCT.Quantum.CanopyLinked

/-!
# Payments in a small homogeneous binary tree
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}


variable {U V L M : Finset (Fin C.size)} {X' : Finset (Fin n)}
    {r s t l : Fin C.size}
variable {ρ : ℕ} {J B : Finset (Fin C.size)}

/-- The certificate for a homogeneous binary tree. T is its set of
labels, U its gates and J the internal gates. Its leaves are direct
readers with controlling bit b. One omitted leaf still leaves
every internal gate payable, though its output may be unfixed. -/
structure Crown (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (ρ : ℕ) (g : Fin C.size) (b : Bool) (T : Finset (Fin n))
    (U J : Finset (Fin C.size)) : Prop where
  labels : T ⊆ D.doubles k X Y
  small : T.card ≤ 6
  ceiling : T.card ≤ ρ
  linked : D.Linked g U
  leaves : ∀ i ∈ T, ∃ r ∈ U, ∃ w, D.Pair r b (.input i) w
  internal : J ⊆ U
  rest : J ⊆ D.rest k X Y
  size : J.card+1 = T.card
  shape : g ∈ D.frontline k X Y ∨ ∃ r s c, D.Pair g c (.gate r) (.gate s)
  safe : D.Safe Y 3 g
  short : T.card ≤ 3 → D.Safe Y 4 g
  leaf : T.card = 1 → D.Safe Y 5 g
  full : D.FixedAt P T b (2*T.card-1) (.gate g) b
  partialPay : ∀ i S, T ⊆ insert i S → J ⊆ D.paid (2*P) Y S b

namespace Crown

variable (a : D.Dense k P X Y ρ) (F : D.Crown k P X Y ρ g b T U J)

include F

lemma pos : 0 < T.card := by rw [← F.size];omega

lemma short_cost : 2*T.card-1 ≤ 11 := by have := F.small;omega

lemma marks_miss : Disjoint (D.marks T) J := by
  apply disjoint_right.mpr
  intro r hr hg
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hg
  exact (mem_sdiff.mp (F.rest hr)).2 (mem_biUnion.mpr ⟨_,F.labels hi,he⟩)

include a

lemma budget (hi : T ⊆ insert i S) (hs : S ⊆ T) :
    (D.paid (2*P) Y S b \ (D.marks S ∪ J)).card + T.card ≤ S.card + 1 := by
  have hm := a.marks_paid (hs.trans F.labels) b
  have ht := union_subset hm (F.partialPay _ _ hi)
  have hq := a.quota (hs.trans F.labels) ((card_le_card hs).trans F.ceiling) b
  have hd : D.marks S ⊆ D.marks T := by
    intro r hr
    obtain ⟨j,hj,he⟩ := mem_biUnion.mp hr
    exact mem_biUnion.mpr ⟨_,hs hj,he⟩
  have h₁ := card_sdiff_add_card_eq_card ht
  rw [card_union_of_disjoint (F.marks_miss.mono_left hd)] at h₁
  have h₂ := a.marks_count (hs.trans F.labels)
  have h₃ := F.size
  omega

lemma one : (D.paid (2*P) Y T b \ (D.marks T ∪ J)).card ≤ 1 := by
  obtain ⟨i,_⟩ := card_pos.mp F.pos
  have h := F.budget a (subset_insert i T) le_rfl
  omega

lemma no_save (hi : i ∈ T) (hg : g < h) (hh : h ∈ D.readers (.input i))
    (hf : D.Saved (2*P) (T.erase i) b h) : False := by
  have he : T ⊆ insert i (T.erase i) := by rw [insert_erase hi]
  have hq := F.budget a he (erase_subset _ _)
  have h₁ := card_erase_add_one hi
  have hs : h ∈ D.paid (2*P) Y (T.erase i) b \ (D.marks (T.erase i) ∪ J) := by
    apply mem_sdiff.mpr
    refine ⟨hf.mem (safe_reader (mem_sdiff.mp (F.labels hi)).1 hh).clear,
      notMem_union.mpr ⟨?_,fun u => hg.not_ge (F.linked.le _ (F.internal u))⟩⟩
    intro u
    obtain ⟨j,hj,hr⟩ := mem_biUnion.mp u
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    exact hji (a.unique_mark (F.labels hj) (F.labels hi) hr hh)
  have := card_pos.mpr ⟨_,hs⟩
  omega

end Crown

end Frame
end QGCT.Quantum.Residual
