module

public import QGCT.Gap.FullBasis

/-!
# Local simplifications in a minimal generating set

A gate is never used to reproduce one of its operands or to
produce a constant. A restriction makes any gate reading a
constant removable, as the result is constant or already an
available input to that gate.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Full

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {I : Finset (Bit n)} {D : Finset (Node n)} {g : Node n}
  {u v f : Bit n} {s : Bool}

theorem op_comm (s a b : Bool) : op s a b = op s b a := by
  cases s <;> cases a <;> cases b <;> rfl

@[simp] theorem op_stuck (s b : Bool) : op s s b = s := by simp [op]
@[simp] theorem op_stuck' (s a : Bool) : op s a s = s := by rw [op_comm,op_stuck]
@[simp] theorem op_diag (s a : Bool) : op s a a = a := by simp [op]; exact Eq.symm

theorem join_comm (s : Bool) (u v : Bit n) : join s u v = join s v u :=
  funext fun _ => op_comm _ _ _

theorem join_eq (hu : u = fun _ => s) (v : Bit n) : join s u v = fun _ => s := by
  funext x
  simp [join,hu]

theorem join_fixed (s : Bool) (h : Fixed u) (v : Bit n) :
    Fixed (join s u v) ∨ join s u v = v := by
  obtain ⟨b,rfl⟩ := h
  by_cases hb : b = s
  · subst b
    exact Or.inl ⟨s,join_eq rfl v⟩
  exact Or.inr (funext fun _ => ite_eq_right hb)

def Pair (g : Node n) (s : Bool) (u v : Bit n) :=
  g.args = {u,v} ∧ g.out = join s u v

theorem Pair.swap (h : Pair g s u v) : Pair g s v u :=
  ⟨h.1.trans (pair_comm _ _),h.2.trans (join_comm _ _ _)⟩

theorem Pair.left (h : Pair g s u v) : u ∈ g.args := by rw [h.1]; simp

theorem Pair.right (h : Pair g s u v) : v ∈ g.args := h.swap.left

theorem describe (h : u ∈ g.args) : g = .flip u ∨ ∃ s v, Pair g s u v := by
  cases g with
  | flip a =>
    have hm : u = a := mem_singleton.mp h
    exact Or.inl (by rw [hm])
  | pair s a b =>
    rcases mem_insert.mp h with rfl | he
    · exact Or.inr ⟨s,b,rfl,rfl⟩
    rw [mem_singleton.mp he]
    exact Or.inr ⟨s,a,Pair.swap ⟨rfl,rfl⟩⟩

theorem Node.equal (g : Node n) (x y : BitString n)
    (h : ∀ u ∈ g.args, u x = u y) : g.out x = g.out y := by
  cases g with
  | flip a => exact congrArg Bool.not (h a (mem_singleton_self _))
  | pair s a b =>
    exact congrArg₂ (op s) (h a (mem_insert_self _ _))
      (h b (mem_insert_of_mem (mem_singleton_self _)))

theorem simplify (h : u ∈ g.args) (hu : Fixed u) :
    Fixed g.out ∨ g.out ∈ g.args := by
  rcases describe h with rfl | ⟨s,v,hv⟩
  · obtain ⟨b,rfl⟩ := hu
    exact Or.inl ⟨!b,rfl⟩
  rw [hv.2]
  rcases join_fixed s hu v with he | he
  · exact Or.inl he
  rw [he]
  exact Or.inr hv.right

theorem Essential.no_fixed (h : Essential I D f) (hg : g ∈ D) (hu : u ∈ g.args) :
    ¬Fixed u := fun hh => (simplify hu hh).elim
      (fun he => h.fresh hg (Or.inr he)) (h.new hg)

theorem Essential.different (h : Essential I D f) (hg : g ∈ D) (hp : Pair g s u v) :
    u ≠ v := by
  rintro rfl
  have he : g.out = u := hp.2.trans (funext fun _ => op_diag _ _)
  exact h.new hg (he.symm ▸ hp.left)

theorem Essential.initial_pair (h : Essential I D f)
    (hd : D.Nonempty) (hn : ∀ u ∈ I, Node.flip u ∉ D) :
    ∃ g ∈ D, ∃ s u v, u ∈ I ∧ v ∈ I ∧ Pair g s u v := by
  obtain ⟨b,hb,hs⟩ := h.initial hd
  have hm : ∀ u ∈ b.args, u ∈ I := fun u hu => (hs u hu).resolve_right (h.no_fixed hb hu)
  cases b with
  | flip u => exact (hn u (hm u (mem_singleton_self _)) hb).elim
  | pair s u v => exact ⟨_,hb,s,u,v,hm _ (mem_insert_self _ _),
      hm v (mem_insert_of_mem (mem_singleton_self _)),rfl,rfl⟩

end QGCT.Gap.Slices.Full
