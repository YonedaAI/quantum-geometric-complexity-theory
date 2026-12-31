module

public import QGCT.Quantum.CanopyStage

/-!
# Large local allowances and fixed gates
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

variable {α : BitString n → Prop}

lemma Holds.scaled (h : D.Holds P T b d α) (hd : d ≤ e*2) :
    D.Holds (2*P) T b e α := by
  obtain ⟨R,hR,hr,hf⟩ := h
  exact ⟨R,hR,hr.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hd),hf⟩

lemma FixedAt.spread (h : D.FixedAt P T b d p c) (hs : T ⊆ S) :
    D.FixedAt P S b d p c := by
  obtain ⟨R,hR,hr,hf⟩ := h
  exact ⟨R,hR,hr,fun x px hx he => hf x px hx (fun j hj => he j (hs hj))⟩

lemma FixedAt.except (h : D.FixedAt P T b d p c) (i : Fin n) :
    D.Holds P (T.erase i) b d (fun x => x i = b → traceAt C x p = c) := by
  obtain ⟨R,hR,hr,hf⟩ := h
  refine ⟨R,hR,hr,fun x px hx he hi => hf x px hx ?_⟩
  intro j hj
  by_cases h : j = i
  · exact h.symm ▸ hi
  exact he _ (mem_erase.mpr ⟨h,hj⟩)

def marks (D : Frame C A π) (T : Finset (Fin n)) :=
  T.biUnion fun i => D.readers (.input i)

structure Dense (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (ρ : ℕ) : Prop extends D.Regular k P X Y where
  positive : 1 ≤ ρ
  strong : D.sealed (2*P) X Y
  maximal : ∀ T, T ⊆ D.active → Disjoint X T → T.card ≤ ρ → ∀ b,
    (D.paid (2*P) Y T b).card ≤ 3*T.card

namespace Dense

variable (a : D.Dense k P X Y ρ)

include a

lemma loose : D.Rules (2*P) X Y :=
  ⟨a.standard,a.aligned,fun g => (a.bound g).trans (by omega),a.strong.full⟩

lemma unique_mark (hi : i ∈ D.doubles k X Y) (hj : j ∈ D.doubles k X Y)
    (hg : g ∈ D.readers (.input i)) (hh : g ∈ D.readers (.input j)) : i = j := by
  obtain ⟨_,ht⟩ := twins_of_double hi hg
  obtain ⟨_,hu⟩ := twins_of_double hj hh
  exact a.unique a.test (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 ht hu

lemma forced (hg : D.Clear Y h) (hn : h ∈ D.exits g)
    (hf : D.FixedAt P T b d (.gate g) c) (hd : d ≤ 22) :
    h ∈ D.paid (2*P) Y T b :=
  a.loose.earn hg hn (d:=11) (Holds.scaled hf hd) (by decide)

lemma quota (ht : T ⊆ D.doubles k X Y) (hc : T.card ≤ ρ) (b : Bool) :
    (D.paid (2*P) Y T b).card ≤ 3*T.card :=
  a.maximal T (fun _ h => active_selected (mem_sdiff.mp (ht h)).1)
    (disjoint_right.mpr fun _ h => unassigned (mem_sdiff.mp (ht h)).1) hc b

lemma marks_count (ht : T ⊆ D.doubles k X Y) :
    2*T.card ≤ (D.marks T).card := by
  let F := fun i => D.readers (.input i)
  have hp : Set.PairwiseDisjoint ↑T F := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun _ h h' => ne (a.unique_mark (ht hi) (ht hj) h h')
  change _ ≤ (T.biUnion F).card
  rw [card_biUnion hp]
  calc
    _ = ∑ _ ∈ T, 2 := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun _ hi => show 1 < (F _).card from
      lt_of_not_ge fun h => (mem_sdiff.mp (ht hi)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (ht hi)).1,h⟩)

lemma marks_paid (ht : T ⊆ D.doubles k X Y) (b : Bool) :
    D.marks T ⊆ D.paid (2*P) Y T b := by
  intro g hg
  obtain ⟨i,hi,hr⟩ := mem_biUnion.mp hg
  exact a.loose.direct (safe_reader (mem_sdiff.mp (ht hi)).1 hr).clear hr hi b

end Dense

end Frame
end QGCT.Quantum.Residual
