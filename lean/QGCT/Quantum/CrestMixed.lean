module

public import QGCT.Quantum.CrestChain

/-!
# A three-label restriction leaves two paid sites outside the chain
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h q u v : Fin C.size} {p w : Wire n C.size} {b : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ} {U : Finset (Fin C.size)}
    {r : Fin C.size}

open scoped Classical

structure Mixed (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (b : Bool)
    (U : Finset (Fin C.size)) (q u v : Fin C.size) : Prop
    extends D.Fortified k P X Y where
  broad : D.Regular k (8*P) X Y
  hqu : q < u
  huv : u < v
  after : v ∈ D.exits u
  labels : T ⊆ D.doubles k X Y
  count : T.card = 3
  represented : ∀ i ∈ T, ∃ g ∈ U, ∃ w, D.Pair g b (.input i) w
  safe : ∀ g ∈ ({q,u,v} : Finset _), D.Clear Y g
  fixed : ∀ g ∈ ({q,u,v} : Finset _), D.FixedAt P T b 7 (.gate g) b
  clean : ∀ g ∈ D.exits u, g ≠ v → g ∉ D.marks T
  middle : ({q,u,v} : Finset _) ⊆ D.rest k X Y
  closed : ∀ g ∈ D.exits u, g ∈ D.rest k X Y → g ∈ ({q,u,v} : Finset _)
  bottom : D.exits v ⊆ D.frontline k X Y
  top_clear : Disjoint (D.exits v) U

def payments (D : Frame C A π) (P : ℕ) (Y : Finset (Fin C.size))
    (T : Finset (Fin n)) (b : Bool) (q u v : Fin C.size) :=
  D.paid (8*P) Y T b \ (D.marks T ∪ {q,u,v})

namespace Mixed

variable (a : D.Mixed k P X Y T b U q u v)

include a

lemma three : ({q,u,v} : Finset _).card = 3 := by
  simp [a.hqu.ne,a.huv.ne,(a.hqu.trans a.huv).ne]

lemma lower : 2 ≤ (D.exits v).card :=
  a.terminal_size (a.safe _ (by simp)) a.bottom

lemma cap : (D.payments P Y T b q u v).card ≤ 2 := by
  have h₁ := a.wide.capacity (fun _ h => active_selected (mem_sdiff.mp (a.labels h)).1)
    (disjoint_right.mpr fun _ h => unassigned (mem_sdiff.mp (a.labels h)).1) a.count b
  have h₂ : D.marks T ∪ {q,u,v} ⊆ D.paid (8*P) Y T b :=
    union_subset (a.broad.marked_paid a.labels b) (fun _ h =>
      (Saved.fixed ((a.fixed _ h).reduce (by decide)) (by decide)).mem (a.safe _ h))
  have h₃ : Disjoint (D.marks T) {q,u,v} := disjoint_left.mpr fun _ h e =>
    (mem_sdiff.mp (a.middle e)).2 (marked_front a.labels h)
  have h₄ := independent.count a.toRegular.independent a.labels
  rw [a.count] at h₄
  rw [payments,card_sdiff_of_subset h₂,card_union_of_disjoint h₃,a.three]
  omega

lemma terminal_payment (hg : g ∈ D.exits v) (hn : g ∉ D.marks T) :
    g ∈ D.payments P Y T b q u v := by
  have h := (a.fixed _ (show v ∈ ({q,u,v} : Finset _) by simp)).reduce (by decide)
  exact mem_sdiff.mpr ⟨a.broad.earn (safe_front (a.bottom hg)).clear hg h (by decide),
    notMem_union.mpr ⟨hn,fun e => (mem_sdiff.mp (a.middle e)).2 (a.bottom hg)⟩⟩

lemma downstream : D.downstream (8*P) Y T b v ⊆ D.payments P Y T b q u v := by
  intro g hg
  obtain ⟨h,h₁,h₂⟩ := mem_filter.mp hg
  refine mem_sdiff.mpr ⟨h,notMem_union.mpr ⟨h₂,?_⟩⟩
  have := a.hqu
  have := a.huv
  simp [h₁.ne',((a.hqu.trans a.huv).trans h₁).ne',(a.huv.trans h₁).ne']

lemma forced (hg : g ∈ D.exits v) (h : g ∈ D.marks T ∨ ∃ i w, D.Pair g b (.input i) w) :
    D.FixedAt (8*P) T b 1 (.gate g) b := by
  have he := a.fixed _ (show v ∈ ({q,u,v} : Finset _) by simp)
  have hs := (safe_front (a.bottom hg)).clear.mass
  rcases h with h|⟨i,w,h⟩
  · obtain ⟨i,hi,hr⟩ := mem_biUnion.mp h
    obtain ⟨_,hp⟩ := a.toRules.two hs hg hr (by simp)
    exact (hp.constant a.toRules he (D.raw _ _ hi)).reduce (by decide)
  obtain ⟨_,hp⟩ := a.toRules.two hs hg h.left (by simp)
  rw [hp.bit h] at hp
  exact (hp.force a.toRules he).reduce (by decide)

lemma fresh (hg : g ∈ D.exits v) (hp : D.Pair g b (.input i) w) :
    g ∉ D.marks T := by
  intro h
  obtain ⟨j,hj,hr⟩ := mem_biUnion.mp h
  obtain ⟨r,hr',p,he⟩ := a.represented j hj
  have hne := ne_of_mem_of_not_mem hr' (disjoint_left.mp a.top_clear hg)
  obtain ⟨_,hh⟩ := a.other (mem_sdiff.mp (a.labels hj)).1 ⟨he.left,hr,hne⟩ he
  have := hp.bit hh
  cases b <;> contradiction

end Mixed

end QGCT.Quantum.Residual.Frame
