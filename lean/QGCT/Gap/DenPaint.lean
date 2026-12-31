module

public import QGCT.Gap.DenForced

/-!
# A coloring at every multiple of the forced denominator

In each stage, split the incoming red share exactly in
half. The table gives the full red, green and blue weights
for every edge.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists.Dyadic

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {k b : ℕ}

def part (m : ℕ) (r : Fin (k+1)) : ℕ := m * 2^(k - r.val)

def red (m : ℕ) (i : Fin k) : ℕ := part m i.succ

theorem half (m : ℕ) (i : Fin k) : part m i.castSucc = 2 * red m i := by
  have he : k - i.castSucc.val = k - i.succ.val + 1 := by simp; omega
  rw [red,part,part,he,pow_succ]
  ring

theorem twice (m : ℕ) (i : Fin k) : 2 * red m i ≤ m * 2^k := by
  rw [← half,part]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

theorem head (m : ℕ) (i : Fin k) (hi : i.val = 0) : 2 * red m i = m * 2^k := by
  rw [← half,part,Fin.val_castSucc,hi,Nat.sub_zero]

theorem next_red (m : ℕ) (i j : Fin k) (he : i.castSucc = j.succ) :
    red m j = 2 * red m i := by rw [← half,he,red]

def tone (r g b : ℕ) (c : Color) := if c = 0 then r else if c = 1 then g else b

def paint (m : ℕ) (e : Edge k) (c : Color) : ℕ :=
  let (i,j) := e
  let b := m * 2^k
  let x := red m i
  if j = 0 then tone (b-2*x) x x c
  else if j = 1 then tone x (b-x) 0 c
  else if j = 2 then tone x 0 (b-x) c
  else if j = 3 then tone (b-x) x 0 c
  else if j = 4 then tone 0 (b-x) x c
  else if j = 5 then tone (2*x) (b-2*x) 0 c
  else if j = 6 then tone 0 x (b-x) c
  else tone (b-2*x) 0 (2*x) c

theorem supported (m : ℕ) : (graph k).Supported (paint m) := by
  rintro ⟨i,j⟩ c
  have hh := head m i
  fin_cases j <;> fin_cases c <;> simp [graph,list,paint,tone]
  grind

theorem exact (m : ℕ) (e : Edge k) : Graph.row (paint m) e = m * 2^k := by
  obtain ⟨i,j⟩ := e
  have ht := twice m i
  rw [row_sum]
  fin_cases j <;> simp [paint,tone] <;> omega

theorem node_bound (m : ℕ) (i : Fin k) (j : Fin 6) (c : Color) :
    (graph k).port (paint m) (node i j) c ≤ m * 2^k := by
  have ht := twice m i
  fin_cases j <;> fin_cases c <;>
    simp [at_a,at_b,at_c,at_d,at_e,at_f,paint,tone] <;> omega

theorem link_bound (m : ℕ) (r : Fin (k+1)) (c : Color) :
    (graph k).port (paint m) (link r) c ≤ m * 2^k := by
  rcases link_cases r with ⟨i,rfl⟩ | ⟨j,rfl,he⟩ | rfl
  · have ht := twice m i
    by_cases hi : i.val = 0
    · rw [first _ _ _ hi]
      fin_cases c <;> simp [paint,tone] <;> omega
    obtain ⟨j,he⟩ := previous i hi
    rw [internal _ _ _ _ he]
    have := next_red m i j he
    fin_cases c <;> simp [paint,tone] <;> omega
  · have ht := twice m j
    rw [last _ _ _ he]
    fin_cases c <;> simp [paint,tone]
    omega
  rw [zero]
  exact Nat.zero_le _

theorem coloring (m : ℕ) : (graph k).Coloring (m * 2^k) (paint m) := by
  refine ⟨supported m,exact m,?_⟩
  rintro (⟨i,j⟩|r) c
  · exact node_bound m i j c
  exact link_bound m r c

theorem feasible (k b : ℕ) :
    (∃ u, (graph k).Coloring b u) ↔ 2^k ∣ b := by
  refine ⟨fun ⟨_,h⟩ => forced h,?_⟩
  rintro ⟨m,rfl⟩
  rw [Nat.mul_comm]
  exact ⟨_,coloring m⟩

end QGCT.Gap.Cover.Separate.Lists.Dyadic
