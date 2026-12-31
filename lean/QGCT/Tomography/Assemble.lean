module

public import QGCT.Tomography.Table

/-!
# Recovering the whole truncated sequence from a ball of states
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Tomography

open QGCT.Rotor Matrix
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {I : Type*} {L : ℕ} {A : Experiment E} {m : Data I} {x : I → E}

def push {L : ℕ} (b : Bool) (i : Index I L) : Index I (L+1) :=
  (i.1,⟨b::i.2.val,by simpa using i.2.property⟩)

def extend {L : ℕ} (i : Index I L) : Index I (L+1) :=
  (i.1,⟨i.2.val,i.2.property.trans (Nat.le_succ L)⟩)

def Follows (A : Experiment E) (v : Index I L → E) :=
  ∀ (i : I) (w : List Bool) (b : Bool) (h : w.length < L),
    A.op b (v (i,⟨w,h.le⟩)) = v (i,⟨b::w,h⟩)

def seeds (v : Index I L → E) (i : I) := v (i,⟨[],Nat.zero_le _⟩)

theorem trajectory {v : Index I L → E} (h : Follows A v) :
    state A (seeds v) L = v := by
  funext p
  obtain ⟨i,w,hw⟩ := p
  change run A (seeds v i) w = v (i,⟨w,hw⟩)
  induction w with
  | nil => rfl
  | cons b w ih =>
    have hl : w.length < L := hw
    rw [run,ih hl.le]
    exact h i w b hl

theorem join_words (L : ℕ) {w : List Bool} (h : w.length ≤ 2*L) :
    ∃ u v : Segment L, u.val.reverse ++ v.val = w := by
  refine ⟨⟨(w.take L).reverse,by simp⟩,⟨w.drop L,by simp; omega⟩,?_⟩
  simp

theorem read_base (h : gram ℂ (state A x L) = base m L) : Fits m (2*L) A x := by
  intro i j w hw
  obtain ⟨u,v,rfl⟩ := join_words L hw
  have hh := congrArg (fun M => M (i,u) (j,v)) h
  change ⟪run A (x i) u.val,run A (x j) v.val⟫_ℂ = _ at hh
  rw [move_left] at hh
  exact hh

theorem read_double (h : Mixed (base m L) (bridge m L) A (state A x L)) :
    Fits m (2*L+1) A x := by
  intro i j w hw
  by_cases hl : w.length ≤ 2*L
  · exact read_base h.1 i j w hl
  let u : Segment L := ⟨(w.take L).reverse,by simp⟩
  have ht : (w.drop L).length = L+1 := by simp; omega
  obtain ⟨b,v,hv⟩ : ∃ b v, w.drop L = b :: v := by
    cases he : w.drop L with
    | nil => rw [he] at ht; simp at ht
    | cons b v => exact ⟨b,v,rfl⟩
  have hv' : v.length ≤ L := by rw [hv,List.length_cons] at ht; omega
  let t : Segment L := ⟨v,hv'⟩
  have he : u.val.reverse ++ b::t.val = w := by simp [u,t,← hv]
  have hh := h.2 b (i,u) (j,t)
  change ⟪run A (x i) u.val,run A (x j) (b::t.val)⟫_ℂ = m i j (u.val.reverse ++ b::t.val) at hh
  rw [move_left,he] at hh
  exact hh

end QGCT.Tomography
