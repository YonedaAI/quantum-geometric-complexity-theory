module

public import QGCT.Quantum.ResidualPins

/-!
# Pricing nonuniform local simplifications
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

def Saved (D : Frame C A π) (P : ℕ) (T : Finset (Fin n))
    (b : Bool) (g : Fin C.size) :=
  ∃ f : Form (Wire n C.size), Light f ∧ f.deps ⊆ (D.form g).deps ∧
    D.Holds P T b 12 (fun x => f.eval (traceAt C x) = sig C g x)

def paid (D : Frame C A π) (P : ℕ) (Y : Finset (Fin C.size))
    (T : Finset (Fin n)) (b : Bool) :=
  D.mass.filter fun g => g ∉ Y ∧ D.Saved P T b g

lemma Saved.mem (h : D.Saved P T b g) (hg : D.Clear Y g) : g ∈ D.paid P Y T b :=
  mem_filter.mpr ⟨hg.mass,hg.free,h⟩

lemma Saved.fixed (hf : D.FixedAt P T b d (.gate g) c) (hd : d ≤ 12) :
    D.Saved P T b g :=
  ⟨_,Light.fixed c,empty_subset _,((Holds.weaken hf hd).map fun _ h => h.symm)⟩

lemma Saved.copy (hg : g ∈ D.readers p)
    (hf : D.Holds P T b d (fun x => sig C g x = traceAt C x p)) (hd : d ≤ 12) :
    D.Saved P T b g :=
  ⟨_,Light.relay p,singleton_subset_iff.mpr (mem_filter.mp hg).2,
    (hf.weaken hd).map (fun _ h => h.symm)⟩

lemma flip (a : D.Rules P X Y) (hl : g ∈ D.live) (h : D.form g = .pass (.lit p false))
    (hf : D.FixedAt P T b d p c) : D.FixedAt P T b (d+1) (.gate g) (!c) := by
  apply (Holds.join hf (a.equation hl T b)).map
  intro x hx
  exact hx.2.trans (by rw [h];change (!traceAt C x p) = _;rw [hx.1])

lemma Rules.collapse (a : D.Rules P X Y) (hg : g ∈ D.mass)
    (h : g ∈ D.readers p) (hf : D.FixedAt P T b d p c) (hd : d ≤ 11) :
    D.Saved P T b g := by
  rcases a.branch hg h with he|⟨r,w,he⟩
  · exact Saved.fixed (flip a (D.mass_live hg) he hf) (by omega)
  by_cases hc : c = r
  · subst c
    exact Saved.fixed (he.force a hf) (by omega)
  have hn : c = !r := by cases c <;> cases r <;> simp_all
  have hcopy := (Holds.join hf (he.value a T b)).map
    (β:=fun x => sig C g x = traceAt C x w)
    (fun _ hx => hx.2.trans (by rw [hx.1,hn,merge_passes]))
  exact Saved.copy he.right hcopy (by omega)

lemma Rules.earn (a : D.Rules P X Y) (hg : D.Clear Y g)
    (h : g ∈ D.readers p) (hf : D.FixedAt P T b d p c) (hd : d ≤ 11) :
    g ∈ D.paid P Y T b := (a.collapse hg.mass h hf hd).mem hg

lemma Rules.direct (a : D.Rules P X Y) (hg : D.Clear Y g)
    (h : g ∈ D.readers (.input i)) (hi : i ∈ T) (b : Bool) :
    g ∈ D.paid P Y T b := a.earn hg h (D.raw P b hi) (by decide)

lemma Rules.force (a : D.Rules P X Y) (hm : g ∈ D.mass) (h : g ∈ D.readers (.input i)) :
    ∃ b c, ∀ T : Finset (Fin n), i ∈ T → D.FixedAt P T b 1 (.gate g) c := by
  rcases a.branch hm h with e|⟨r,w,e⟩
  · exact ⟨false,true,fun _ hi => flip a (D.mass_live hm) e (D.raw _ _ hi)⟩
  exact ⟨r,r,fun _ hi => e.force a (D.raw _ _ hi)⟩

lemma Saved.edit (h : D.Saved P T b g) (hs : T.card ≤ 2)
    (hg : g ∈ Z) :
    ∃ R Q f, D.Edit P T Z ∅ Z (fun _ => b) g R Q f := by
  obtain ⟨f,hf,hd,R,hr,hc,he⟩ := h
  refine ⟨R,T,f,hr,hc,le_rfl,hs,hf.ordinary,fun _ => hf,?_,he⟩
  intro q hq
  have hp := D.prior _ _ (hd hq)
  exact ⟨hp.1,hp.2,notMem_empty _,g,hg,hd hq⟩

lemma Rules.limit (a : D.Rules P X Y) (ha : T ⊆ D.active) (hx : Disjoint X T)
    (hs : T.card ≤ 2) (b : Bool) :
    (D.paid P Y T b).card < 4*T.card ∨ D.paid P Y T b = ∅ := by
  by_cases h : 4*T.card ≤ (D.paid P Y T b).card
  · right
    let F := D.paid P Y T b
    have hf : D.Batch P T F ∅ F (fun _ => b) := by
      refine ⟨ha,filter_subset _ _,empty_subset _,le_rfl,by unfold F;omega,by omega,notMem_empty _,by simp,?_⟩
      intro g hg
      have hg' := (mem_sdiff.mp hg).1
      exact (mem_filter.mp hg').2.2.edit hs hg'
    exact a.pack _ _ _ _ _ hf hx
      (disjoint_left.mpr fun _ e f => (mem_filter.mp f).2.1 e) h
  exact Or.inl (lt_of_not_ge h)

lemma Rules.no_alias (a : D.Rules P X Y) (hg : D.Clear Y g)
    (h : D.Saved P ∅ b g) : False := by
  have he := (a.limit (empty_subset _) (disjoint_empty_right _) (by simp) b).resolve_left (by simp)
  exact (card_pos.mpr ⟨_,h.mem hg⟩).ne' (by rw [he];rfl)

lemma Rules.three (a : D.Rules P X Y) (hi : i ∈ D.selected k X Y) (b : Bool) :
    (D.paid P Y {i} b).card ≤ 3 := by
  rcases a.limit (singleton_subset_iff.mpr (active_selected hi))
      (disjoint_singleton_right.mpr (unassigned hi)) (by simp) b with h|h
  · rw [card_singleton] at h
    omega
  simp [h]

lemma sealed.six (h₀ : D.sealed P X Y) (hi : i ∈ D.selected k X Y)
    (hj : j ∈ D.selected k X Y) (b : Bool) :
    (D.paid P Y {i,j} b).card ≤ 6 := by
  have hs : ({i,j} : Finset (Fin n)).card ≤ 2 := card_le_two
  have hx : Disjoint X {i,j} := by simp [unassigned hi,unassigned hj]
  by_contra! hn
  let F := D.paid P Y {i,j} b
  have hf : D.Batch P {i,j} F ∅ F (fun _ => b) := by
    refine ⟨insert_subset (active_selected hi) (singleton_subset_iff.mpr
      (active_selected hj)),filter_subset _ _,empty_subset _,le_rfl,
      by unfold F;omega,by omega,notMem_empty _,by simp,?_⟩
    intro g hg
    have hg' := (mem_sdiff.mp hg).1
    exact (mem_filter.mp hg').2.2.edit hs hg'
  have he := h₀ _ _ _ _ _ hf hx (disjoint_left.mpr fun _ e f => (mem_filter.mp f).2.1 e)
  change 6 < F.card at hn
  rw [he,card_empty] at hn
  omega

end Frame

end QGCT.Quantum.Residual
