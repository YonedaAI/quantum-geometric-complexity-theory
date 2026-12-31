module

public import QGCT.Quantum.ResidualSelected

/-!
# Composing local implications without a global restriction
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

/-- The implication uses at most d times the current bound on old
contexts, and also the designated inputs T set to the bit b. -/
def Holds (D : Frame C A π) (P : ℕ) (T : Finset (Fin n))
    (b : Bool) (d : ℕ) (u : BitString n → Prop) : Prop :=
  ∃ R ⊆ A \ D.active, R.card ≤ d*P ∧
    ∀ x, π x → Fixed x D.z R → Fixed x (fun _ => b) T → u x

variable {α β γ : BitString n → Prop}

lemma Holds.map (h : D.Holds P T b d α) (f : ∀ x, α x → β x) : D.Holds P T b d β := by
  obtain ⟨R,hr,hc,hu⟩ := h
  exact ⟨R,hr,hc,fun x px hx he => f x (hu _ px hx he)⟩

lemma Holds.join (h : D.Holds P T b d α) (h' : D.Holds P T b e β) :
    D.Holds P T b (d+e) (fun x => α x ∧ β x) := by
  obtain ⟨R,hr,hc,hu⟩ := h
  obtain ⟨S,hs,hd,hv⟩ := h'
  refine ⟨R ∪ S,union_subset hr hs,(card_union_le _ _).trans ?_,?_⟩
  · rw [add_mul]
    exact Nat.add_le_add hc hd
  exact fun x px hx he => ⟨hu x px (fun _ h => hx _ (mem_union_left _ h)) he,
    hv x px (fun _ h => hx _ (mem_union_right _ h)) he⟩

lemma Holds.weaken (h : D.Holds P T b d α) (he : d ≤ e) : D.Holds P T b e α := by
  obtain ⟨R,hr,hc,hu⟩ := h
  exact ⟨R,hr,hc.trans (Nat.mul_le_mul_right _ he),hu⟩

lemma Rules.equation (a : D.Rules P X Y) (hg : g ∈ D.live) (T : Finset (Fin n)) (b : Bool) :
    D.Holds P T b 1 (fun x => sig C g x = (D.form g).eval (traceAt C x)) := by
  refine ⟨D.context g,?_,by simpa using a.bound g,fun _ px h _ => (D.explain _ hg _ px h).symm⟩
  exact fun _ h => mem_sdiff.mpr ⟨a.aligned g h,disjoint_left.mp (D.free g) h⟩

def FixedAt (D : Frame C A π) (P : ℕ) (T : Finset (Fin n))
    (b : Bool) (d : ℕ) (p : Wire n C.size) (c : Bool) :=
  D.Holds P T b d (fun x => traceAt C x p = c)

lemma raw (D : Frame C A π) (P : ℕ) (b : Bool) (hi : i ∈ T) :
    D.FixedAt P T b 0 (.input i) b :=
  ⟨∅,empty_subset _,by simp,fun x _ _ h => h _ hi⟩

def Pair (D : Frame C A π) (g : Fin C.size) (b : Bool) (p w : Wire n C.size) :=
  D.form g = merge b p w ∨ D.form g = merge b w p

lemma Pair.swap (h : D.Pair g b p w) : D.Pair g b w p := h.symm

lemma Pair.deps (h : D.Pair g b p w) : (D.form g).deps = {p,w} := by
  rcases h with h|h
  · rw [h,merge_deps]
  rw [h,merge_deps,pair_comm]

lemma Pair.binary (h : D.Pair g b p w) : g ∈ D.binary := by
  rw [D.mem_binary]
  rcases h with h|h <;> rw [h] <;> rfl

lemma Pair.left (h : D.Pair g b p w) : g ∈ D.readers p :=
  mem_filter.mpr ⟨D.binary_subset h.binary,by rw [h.deps];simp⟩

lemma Pair.right (h : D.Pair g b p w) : g ∈ D.readers w := h.swap.left

lemma Pair.value (h : D.Pair g b p w) (a : D.Rules P X Y) (T : Finset (Fin n)) (c : Bool) :
    D.Holds P T c 1 (fun x => sig C g x = operation b (traceAt C x p) (traceAt C x w)) := by
  apply (a.equation (D.binary_subset h.binary) T c).map
  intro x hx
  rcases h with h|h
  · rw [hx,h,merge_eval]
  rw [hx,h,merge_eval,merge_comm]

lemma Pair.force {r : Bool} (h : D.Pair g b p w) (a : D.Rules P X Y)
    (hf : D.FixedAt P T r d p b) : D.FixedAt P T r (d+1) (.gate g) b := by
  apply (Holds.join hf (h.value a T r)).map
  intro x hx
  exact hx.2.trans (by rw [hx.1,merge_forces])

lemma Pair.constant {r s : Bool} (h : D.Pair g b p w) (a : D.Rules P X Y)
    (hf : D.FixedAt P T r d p s) (hw : D.FixedAt P T r e w s) :
    D.FixedAt P T r (d+e+1) (.gate g) s := by
  apply ((Holds.join hf hw).join (h.value a T r)).map
  intro x hx
  exact hx.2.trans (by rw [hx.1.1,hx.1.2,merge_both])

lemma Rules.branch (a : D.Rules P X Y) (hm : g ∈ D.mass) (h : g ∈ D.readers p) :
    D.form g = .pass (.lit p false) ∨ ∃ b w, D.Pair g b p w := by
  have hp := (mem_filter.mp h).2
  rcases shape a.standard hm with ⟨q,hq⟩ | ⟨b,u,v,hg⟩
  · rw [hq] at hp
    exact Or.inl (by rw [hq,mem_singleton.mp hp])
  rw [hg,merge_deps] at hp
  rcases mem_insert.mp hp with rfl|h'
  · exact Or.inr ⟨b,v,Or.inl hg⟩
  rw [mem_singleton.mp h']
  exact Or.inr ⟨b,u,Or.inr hg⟩

end Frame

end QGCT.Quantum.Residual
