module

public import QGCT.Quantum.PanelSeparation

/-!
# All degree comparisons and reciprocal edges in one circuit
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Panel

open QGCT.Quantum.Switch

variable {m : ℕ} {x y z : BitString (m*m)} {u v w : Fin m}

lemma total_map {n : ℕ} {α : Type} (L : List α) (f : α → BooleanFunction n) (x : BitString n) :
    total (L.map f) x = (L.map fun i => if f i x then 1 else 0).sum := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons,List.map_cons,total,List.sum_cons,ih]
    cases f i x <;> rfl

abbrev TestIndex := Bool × Option (Fin 6)

def targets (b : Bool) (v : Fin m) :=
  Set.range (fun (i : TestIndex) (x : BitString (m*m)) =>
    decide (threshold m i.1 i.2 ≤ (neighbors b v x).card))

def counts (m : ℕ) := ⋃ p : Bool × Fin m, targets p.1 p.2

lemma degree_cost (hm : 65536 ≤ m) (b : Bool) (v : Fin m) :
    Synthesis interpretation (inputs (m*m)) (targets b v) (14*m) := by
  let L := (univ.erase v).toList
  let f (u : Fin m) : BooleanFunction (m*m) := fun x => x (arc b v u)
  have hs : pool (L.map f) ⊆ inputs (m*m) := by
    intro g hg
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hg
    exact ⟨_,rfl⟩
  have hl : (L.map f).length ≤ m := by
    rw [List.length_map]
    simp [L]
  have he (x) : total (L.map f) x = (neighbors b v x).card := by
    rw [total_map,sum_map_toList,sum_boole,Nat.cast_id]
    rfl
  have hc : Fintype.card TestIndex ≤ 64 := by simp [TestIndex]
  simpa only [targets,he] using shared_thresholds hc
    (fun i => threshold m i.1 i.2) hs hl hm

lemma counts_cost (hm : 65536 ≤ m) :
    Synthesis interpretation (inputs (m*m)) (counts m) (28*(m*m)) := by
  apply (Synthesis.iUnion _ _ (fun p : Bool × Fin m => degree_cost hm p.1 p.2)).mono
    Set.Subset.rfl Set.Subset.rfl
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

lemma view_count (d b : Bool) (r : Option (Fin 6)) (v : Fin m) :
    (fun x => reaches b r v (view d x)) ∈ counts m := by
  apply Set.mem_iUnion.mpr
  refine ⟨(if d then !b else b,v),(b,r),?_⟩
  funext x
  cases d <;> simp [view,reaches,reverse_neighbors]

def mutuals (m : ℕ) := Set.range fun p : Fin m × Fin m => reciprocal p.1 p.2

lemma mutuals_cost (m : ℕ) :
    Synthesis interpretation (inputs (m*m)) (mutuals m) (m*m) := by
  have hr (p : Fin m × Fin m) :
      Synthesis interpretation (inputs (m*m)) {reciprocal p.1 p.2} 1 := by
    exact (Synthesis.of_mem (s:=inputs (m*m)) (f:=fun x => x (edge p.1 p.2)) ⟨_,rfl⟩).and
      (Synthesis.of_mem (s:=inputs (m*m)) (f:=fun x => x (edge p.2 p.1)) ⟨_,rfl⟩)
  simpa [mutuals] using Synthesis.family _ _ hr

lemma view_reciprocal (b : Bool) (u v : Fin m) :
    (fun x => reciprocal u v (view b x)) ∈ mutuals m := by
  refine ⟨(u,v),?_⟩
  funext x
  cases b <;> simp [view,reciprocal,Bool.and_comm]

lemma view_edge (b : Bool) (u v : Fin m) :
    (fun x => view b x (edge u v)) ∈ inputs (m*m) := by
  cases b
  · exact ⟨edge u v,rfl⟩
  exact ⟨edge v u,funext fun x => (reverse_edge x u v).symm⟩

end QGCT.Quantum.Panel
