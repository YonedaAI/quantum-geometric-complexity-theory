module

public import QGCT.Quantum.TowerUpgrade

/-!
# Swaps and controlled-boundary width on simultaneous projections
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope QGCT.Quantum.Residual.Tower

namespace QGCT.Quantum.Residual.Frame

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon

variable {m k t d K P : ℕ} {C : Circuit signature (m*m) 1}
    {i j : Fin (m*m)} {S T X : Finset (Fin (m*m))} {h : Fin C.size}
    {B F : Finset (Fin m)} {x : BitString (m*m)}
    {π : BitString (m*m) → Prop}
    {Y : Finset (Fin C.size)}

open scoped Classical

variable {A : Finset (Fin (m*m))} {D G : Frame C A π}

lemma pin_table (h : Projects π B d) (hi : i ∈ eligible B)
    (hv : i ∈ T) (ht : T.card ≤ d) :
    ∃ w, ∀ x, π (mix T x w) ∧ directedHamiltonian m (mix T x w) = x i := by
  obtain ⟨w,hw⟩ := h _ hi T hv ht
  refine ⟨w,fun x => ?_⟩
  have hx := hw (mix T x w) (by intro u hu;simp [mix,hu])
  exact ⟨hx.1,hx.2.trans (by simp [mix,hv])⟩

lemma swaps_on (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (h : Projects π B d) (hb : D.Bound P) (ha : D.active ⊆ eligible B)
    (hd : 2*(k*P)+2 ≤ d) : D.SwapTest k := by
  intro i hi j hj hn he hf
  let T := insert i (insert j (D.locks i ∪ D.locks j))
  have ht : T.card ≤ d := by
    have := card_insert_le i (insert j (D.locks i ∪ D.locks j))
    have := card_insert_le j (D.locks i ∪ D.locks j)
    have := card_union_le (D.locks i) (D.locks j)
    have := D.lock_cost hb he
    have := D.lock_cost hb hf
    unfold T
    omega
  obtain ⟨w,hw⟩ := pin_table h (ha hi) (mem_insert_self _ _) ht
  let u (b : Bool) := Function.update (Function.update D.z j (!b)) i b
  have hs (b : Bool) : directedHamiltonian m (mix T (u b) w) = b :=
    (hw _).2.trans (by simp [u])
  refine ⟨_,_,(hw (u false)).1,(hw (u true)).1,?_,?_,?_,?_,D.out_change hc (by rw [hs,hs];decide)⟩
  · intro r hr
    simp only [mem_insert,mem_singleton,not_or] at hr
    simp [u,mix,hr.1,hr.2]
  · intro r hr q hq
    have hh : q ∈ D.locks i ∪ D.locks j := by
      rcases mem_insert.mp hr with rfl|e
      · exact mem_union_left _ hq
      exact mem_union_right _ (mem_singleton.mp e ▸ hq)
    have hfree : Disjoint (D.locks i ∪ D.locks j) D.active :=
      disjoint_union_left.mpr ⟨D.locked_free _,D.locked_free _⟩
    have hni := ne_of_mem_of_not_mem hh (disjoint_right.mp hfree hi)
    have hnj := ne_of_mem_of_not_mem hh (disjoint_right.mp hfree hj)
    simp [u,mix,hh,hni,hnj]
  · simp [u,mix,hn.symm]
  simp [u,mix,hn.symm]

lemma Halt.dense_on (a : D.Halt G P 2 X Y)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (h : Projects π B d) (ha : G.active ⊆ eligible B)
    (hd : 2*(k*P)+2 ≤ d) : G.Dense k P X Y 2 := by
  refine ⟨⟨⟨a.standard,a.aligned,a.bound,(a.maximal.sealed (by omega) le_rfl).full⟩,
    Or.inl (a.maximal.sealed (by omega) le_rfl),
    swaps_on hc h a.bound ha hd,?_⟩,by omega,a.maximal.sealed le_rfl le_rfl,
    fun _ ha hx ht b => a.maximal.cap ha hx (by omega) ht b⟩
  intro i hi Q hn hs z
  obtain ⟨w,hw⟩ := pin_table h (ha (active_selected hi)) (T:=insert i Q)
    (mem_insert_self _ _) ((card_insert_le _ _).trans (by omega))
  let u (b : Bool) := Function.update z i b
  have he (b : Bool) : directedHamiltonian m (mix (insert i Q) (u b) w) = b :=
    (hw _).2.trans (by simp [u])
  refine ⟨_,_,(hw (u false)).1,(hw (u true)).1,?_,?_,G.out_change hc (by rw [he,he];decide)⟩
  · intro q hq
    simp [mix,u,hq,ne_of_mem_of_not_mem hq hn]
  intro q hq
  simp [mix,u,notMem_singleton.mp hq]

theorem Box.exceeds {U : Finset (Fin C.size)} (a : D.Regular k P X Y)
    (v : D.Box k X Y i U) (hb : D.Bound K)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (h : Projects π B d) (ha : D.active ⊆ eligible B)
    (hd : Fence.allowance K k t ≤ d) : t < U.card := by
  by_contra! hu
  obtain ⟨V,J,E,hl,hB,hg,hj⟩ := v.fence a
  have ht := E.cost hb ((card_le_card hl).trans hu)
    ((card_le_card hB).trans hu) (fun _ h => affordable (hj _ h))
    (fun _ h => le_trans (Nat.le_add_right _ _) (hg _ h).2)
  obtain ⟨z,hz⟩ := h _ (ha E.active) (E.labels ∪ E.pins)
    (mem_union_left _ (mem_insert_self _ _)) (by omega)
  refine E.obstructs (fun h => (hg _ h).1 rfl) z ?_
  intro x hx
  have he : traceAt C x (C.outputs 0) = directedHamiltonian m x := congrFun (hc x) 0
  rw [D.output] at he
  exact ⟨(hz x hx).1,he.trans (hz x hx).2⟩

end QGCT.Quantum.Residual.Frame
