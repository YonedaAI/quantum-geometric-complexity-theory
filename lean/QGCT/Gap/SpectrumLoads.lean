module

public import QGCT.Gap.SpectrumGraph

/-!
# Reading the incidence sums on a variable cycle and at a constraint

The two-color edges route one scalar through all the
occurrences of a variable. The endpoints of the three-color
edge impose the arithmetic relation.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Spectrum

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V E I : Type} {n m k b N M : ℕ}

open Separate.Lists

namespace Network

variable [Fintype V] [Fintype E] {A : System V E}

variable {u : Edge V E → Color → ℕ}

variable (A u) (c : Color)

theorem expand (p : Point V E) :
    (graph A).port u p c =
      (∑ i : Occ V E, ∑ j : Fin 6, if (graph A).adjacent p (near i j) then u (near i j) c else 0) +
      (∑ e : E, ∑ j : Fin 2, if (graph A).adjacent p (far e j) then u (far e j) c else 0) := by
  rw [Separate.Lists.Graph.port,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]

theorem at_p (i : Occ V E) :
    (graph A).port u (node i 0) c = u (near i 0) c +
      (u (near ((ring A).next.symm i) 2) c + u (near i 3) c) := by
  rw [expand]
  simp [Fin.sum_univ_succ,Separate.Lists.Graph.adjacent,graph,left,right,near,far,
    ← (ring A).next.symm_apply_eq,sum_add_distrib]

theorem at_q (i : Occ V E) :
    (graph A).port u (node i 1) c =
      u (near i 0) c + (u (near i 1) c + u (near i 4) c) := by
  rw [expand]
  simp [Fin.sum_univ_succ,Separate.Lists.Graph.adjacent,graph,left,right,near,far,
    sum_add_distrib]

theorem at_r (i : Occ V E) :
    (graph A).port u (node i 2) c =
      u (near i 1) c + (u (near i 2) c + u (near i 5) c) := by
  rw [expand]
  simp [Fin.sum_univ_succ,Separate.Lists.Graph.adjacent,graph,left,right,near,far,
    sum_add_distrib]

theorem at_a (e : E) :
    (graph A).port u (gate e 0) c =
      u (near (slot e 0) 3) c + (u (far e 0) c + u (far e 1) c) := by
  rw [expand]
  simp [Fin.sum_univ_succ,Separate.Lists.Graph.adjacent,graph,left,right,near,far,
    terminal_a,sum_add_distrib]

theorem at_b (e : E) :
    (graph A).port u (gate e 1) c =
      (u (near (slot e 2) 3) c + u (near (slot e 1) 5) c) + u (far e 0) c := by
  rw [expand]
  simp [Fin.sum_univ_succ,Separate.Lists.Graph.adjacent,graph,left,right,near,far,
    terminal_b,sum_add_distrib]

theorem at_flip (e : E) :
    (graph A).port u (gate e 2) c =
      u (near (slot e 1) 4) c + u (far e 1) c := by
  rw [expand]
  simp [Fin.sum_univ_succ,Separate.Lists.Graph.adjacent,graph,left,right,near,far,
    terminal_flip]

def index (j : Fin 3) : Fin 6 := ⟨j.val + 3,by omega⟩

theorem leaf_incident (i : Occ V E) (j : Fin 3) (d : Edge V E)
    (hd : (graph A).adjacent (leaf i j) d) : d = near i (index j) := by
  have hn (r : Occ V E) (s : Fin 3) : leaf i j ≠ node r s := by simp [leaf,node]
  have hg (e : E) (s : Fin 3) : leaf i j ≠ gate e s := by simp [leaf,gate]
  rcases d with ⟨r,s⟩ | ⟨e,s⟩ <;> fin_cases s <;>
    simp [Separate.Lists.Graph.adjacent,graph,left,right,hn,hg] at hd
  all_goals
    obtain ⟨rfl,rfl⟩ := leaf_unique _ _ _ _ hd
    rfl

theorem at_leaf (i : Occ V E) (j : Fin 3) :
    (graph A).port u (leaf i j) c ≤ u (near i (index j)) c := by
  rw [Separate.Lists.Graph.port,sum_eq_single (near i (index j))]
  · split <;> omega
  · exact fun d _ hn => ite_eq_right (fun hd => hn (leaf_incident A i j d hd))
  simp

end Network

end QGCT.Gap.Cover.Spectrum
