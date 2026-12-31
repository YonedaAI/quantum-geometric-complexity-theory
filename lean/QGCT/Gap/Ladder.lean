module

public import QGCT.Gap.FourBlocks

/-!
# Chains of triples with a distinguished boundary pair

One step uses a boundary {z,u} and introduces two fresh variables v,d.
The requests are A={z,u,v}, B={z,v,d}, C={u,v,d}. The new boundary
is X={z,v}. The other two intended helpers are Y={u,v}, H={v,d}.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n k : ℕ} {F : Family n} {D : Pair n}

def pair (x y : Fin n) (h : x ≠ y) : Pair n :=
  ⟨{x,y},card_eq_two.mpr ⟨x,y,h,rfl⟩⟩

def triangle (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Triple n :=
  ⟨{x,y,z},by simp [hxy,hxz,hyz]⟩

structure Gadget (n : ℕ) where
  z : Fin n
  u : Fin n
  v : Fin n
  d : Fin n
  zu : z ≠ u
  zv : z ≠ v
  zd : z ≠ d
  uv : u ≠ v
  ud : u ≠ d
  vd : v ≠ d

namespace Gadget

variable (g : Gadget n)

def start := pair g.z g.u g.zu
def X := pair g.z g.v g.zv
def Y := pair g.u g.v g.uv
def H := pair g.v g.d g.vd
def A := triangle g.z g.u g.v g.zu g.zv g.uv
def B := triangle g.z g.v g.d g.zv g.zd g.vd
def C := triangle g.u g.v g.d g.uv g.ud g.vd

def attach (F : Family n) := insert g.A (insert g.B (insert g.C F))

def Fresh (F : Family n) : Prop := ∀ T ∈ F, g.v ∉ T.val ∧ g.d ∉ T.val

def Old (P : Pair n) : Prop := g.v ∉ P.val ∧ g.d ∉ P.val

theorem not_old_X : ¬g.Old g.X := by simp [Old,X,pair]

theorem not_old_Y : ¬g.Old g.Y := by simp [Old,Y,pair]

theorem old_start : g.Old g.start := by
  simp [Old,start,pair,g.zv.symm,g.uv.symm,g.zd.symm,g.ud.symm]

theorem X_ne_Y : g.X ≠ g.Y := by
  intro he
  have hu : g.z ∈ g.X.val := by simp [X,pair]
  rw [he] at hu
  simp [Y,pair,g.zu,g.zv] at hu

theorem A_ne_B : g.A ≠ g.B := by
  intro he
  have hu : g.u ∈ g.A.val := by simp [A,triangle]
  rw [he] at hu
  simp [B,triangle,g.zu.symm,g.uv,g.ud] at hu

theorem A_ne_C : g.A ≠ g.C := by
  intro he
  have hu : g.z ∈ g.A.val := by simp [A,triangle]
  rw [he] at hu
  simp [C,triangle,g.zu,g.zv,g.zd] at hu

theorem B_ne_C : g.B ≠ g.C := by
  intro he
  have hu : g.z ∈ g.B.val := by simp [B,triangle]
  rw [he] at hu
  simp [C,triangle,g.zu,g.zv,g.zd] at hu

theorem attach_card (hf : g.Fresh F) : (g.attach F).card = F.card + 3 := by
  have ha : g.A ∉ F := fun h => (hf _ h).1 (by simp [A,triangle])
  have hb : g.B ∉ F := fun h => (hf _ h).1 (by simp [B,triangle])
  have hc : g.C ∉ F := fun h => (hf _ h).1 (by simp [C,triangle])
  simp [attach,ha,hb,hc,g.A_ne_B,g.A_ne_C,g.B_ne_C]

theorem start_A : Hit g.A g.start := by simp [Hit,A,start,pair,triangle]
theorem X_A : Hit g.A g.X := by simp [Hit,A,X,pair,triangle]
theorem X_B : Hit g.B g.X := by simp [Hit,B,X,pair,triangle]
theorem Y_A : Hit g.A g.Y := by simp [Hit,A,Y,pair,triangle]
theorem Y_C : Hit g.C g.Y := by simp [Hit,C,Y,pair,triangle]
theorem H_B : Hit g.B g.H := by simp [Hit,B,H,pair,triangle]
theorem H_C : Hit g.C g.H := by simp [Hit,C,H,pair,triangle]
theorem Y_not_B : ¬Hit g.B g.Y := by simp [Hit,B,Y,pair,triangle,insert_subset_iff,g.zu.symm,g.uv,g.ud]
theorem X_not_C : ¬Hit g.C g.X := by simp [Hit,C,X,pair,triangle,insert_subset_iff,g.zu,g.zv,g.zd]

theorem hit_A (h : Hit g.A D) : D = g.X ∨ D = g.Y ∨ D = g.start := by
  have hx : g.X ≠ g.start := fun he => g.not_old_X (he.symm ▸ g.old_start)
  have hy : g.Y ≠ g.start := fun he => g.not_old_Y (he.symm ▸ g.old_start)
  have hs : ({g.X,g.Y,g.start} : Graph n) ⊆ complete g.A.val := by
    simp [insert_subset_iff,show g.X.val ⊆ g.A.val from g.X_A,
      show g.Y.val ⊆ g.A.val from g.Y_A,show g.start.val ⊆ g.A.val from g.start_A]
  have he := eq_of_subset_of_card_le hs (by
    rw [complete_card,g.A.property]
    simp [g.X_ne_Y,hx,hy])
  have hd : D ∈ complete g.A.val := mem_complete.mpr h
  simpa [← he] using hd

theorem hit_not_old {T : Triple n} {x : Fin n} (ht : T.val = {x,g.v,g.d}) (h : Hit T D) :
    ¬g.Old D := by
  intro ho
  have hs : D.val ⊆ {x} := by
    intro i hi
    have hu := h hi
    rw [ht,mem_insert,mem_insert,mem_singleton] at hu
    apply mem_singleton.mpr
    exact hu.resolve_right (fun he => he.elim (fun h => ho.1 (h ▸ hi)) (fun h => ho.2 (h ▸ hi)))
  have hc := card_le_card hs
  rw [D.property,card_singleton] at hc
  omega

theorem hit_B (h : Hit g.B D) : ¬g.Old D := g.hit_not_old (x := g.z) rfl h
theorem hit_C (h : Hit g.C D) : ¬g.Old D := g.hit_not_old (x := g.u) rfl h

end Gadget

inductive Ladder : ℕ → Family n → Pair n → Prop where
  | base (D : Pair n) : Ladder 0 ∅ D
  | step {k : ℕ} {F : Family n} (g : Gadget n) (h : Ladder k F g.start) (hf : g.Fresh F) :
      Ladder (k+1) (g.attach F) g.X

theorem Ladder.card (h : Ladder k F D) : F.card = 3*k := by
  induction h with
  | base => simp
  | step g _ hf ih => rw [g.attach_card hf,ih,Nat.mul_succ]

/-- The construction needs exactly two new coordinates per step. -/
theorem ladder_exists (k n : ℕ) (hn : 2*k+2 ≤ n) :
    ∃ (F : Family n) (z u : Fin n) (hz : z ≠ u), Ladder k F (pair z u hz) ∧
      z.val < 2*k+2 ∧ u.val < 2*k+2 ∧ ∀ T ∈ F, ∀ i ∈ T.val, i.val < 2*k+2 := by
  induction k with
  | zero => exact ⟨∅,⟨0,by omega⟩,⟨1,by omega⟩,by simp,Ladder.base _,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨F,z,u,hzu,hL,hz,hu,hf⟩ := ih (by omega)
    let v : Fin n := ⟨2*k+2,by omega⟩
    let d : Fin n := ⟨2*k+3,by omega⟩
    have hv : v.val = 2*k+2 := rfl
    have hd : d.val = 2*k+3 := rfl
    let g : Gadget n := ⟨z,u,v,d,hzu,by omega,by omega,by omega,by omega,by omega⟩
    have hnew : g.Fresh F := by
      intro T ht
      exact ⟨fun h => (show v.val < 2*k+2 from hf T ht v h).ne hv,
        fun h => by have := hf T ht d h; omega⟩
    refine ⟨g.attach F,z,v,g.zv,Ladder.step g hL hnew,by omega,by omega,?_⟩
    intro T ht i hi
    simp only [Gadget.attach,mem_insert] at ht
    rcases ht with rfl | rfl | rfl | ht
    · change i ∈ ({z,u,v} : Finset _) at hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> omega
    · change i ∈ ({z,v,d} : Finset _) at hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> omega
    · change i ∈ ({u,v,d} : Finset _) at hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> omega
    have := hf T ht i hi
    omega

end QGCT.Gap.Cover
