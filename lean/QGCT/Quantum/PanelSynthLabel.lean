module

public import QGCT.Quantum.PanelSynthCount

/-!
# Synthesis of endpoint labels in each orientation
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Panel

open QGCT.Quantum.Switch

variable {m : ℕ} {x y z : BitString (m*m)} {u v w : Fin m}

def source (m : ℕ) := inputs (m*m) ∪ (counts m ∪ mutuals m)

def poles (m : ℕ) (b : Bool) :=
  Set.range (fun p : Fin 6 × Fin m => fun x => hub p.1 p.2 (view b x))

def marks (m : ℕ) (b : Bool) :=
  Set.range (fun p : Fin 6 × Fin m => fun x => label p.1 p.2 (view b x))

def stage (m : ℕ) (b : Bool) := source m ∪ (poles m b ∪ marks m b)

lemma pole_cost (b : Bool) (m) :
    Synthesis interpretation (source m) (poles m b) (6*m) := by
  have h (p : Fin 6 × Fin m) :
      Synthesis interpretation (source m) {fun x => hub p.1 p.2 (view b x)} 1 := by
    have hv (d) : Synthesis interpretation (source m)
        {fun x => reaches d (some p.1) p.2 (view b x)} 0 :=
      Synthesis.of_mem (Or.inr (Or.inl (view_count _ _ _ _)))
    exact (hv false).and (hv true)
  simpa [poles] using Synthesis.family _ _ h

lemma mark_cost (b : Bool) (r : Fin 6) (v : Fin m) :
    Synthesis interpretation (source m ∪ poles m b)
      {fun x => label r v (view b x)} (2*m+1) := by
  have h (u) : Synthesis interpretation (source m ∪ poles m b)
      {fun x => hub r u (view b x) && reciprocal v u (view b x)} 1 := by
    have hf : Synthesis interpretation (source m ∪ poles m b)
        {fun x => hub r u (view b x)} 0 :=
      Synthesis.of_mem (Or.inr ⟨(r,u),rfl⟩)
    exact hf.and (Synthesis.of_mem (Or.inl (Or.inr (Or.inr (view_reciprocal b v u)))))
  unfold label
  refine (Synthesis.exists_mem (univ.erase v)
    (fun u x => hub r u (view b x) && reciprocal v u (view b x))
    (fun _ => 1) (fun u _ => h u)).mono Set.Subset.rfl ?_ ?_
  · rw [Set.singleton_subset_iff,Set.mem_singleton_iff]
    funext x
    apply Bool.eq_iff_iff.mpr
    simp
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

lemma stage_cost (m : ℕ) (b : Bool) :
    Synthesis interpretation (source m) (poles m b ∪ marks m b) (12*(m*m)+12*m) := by
  have h (p : Fin 6 × Fin m) := mark_cost b p.1 p.2
  apply ((pole_cost b m).comp (Synthesis.family _ _ h)).mono Set.Subset.rfl Set.Subset.rfl
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

lemma positive_cost (m : ℕ) (b : Bool) :
    Synthesis interpretation (stage m b) {fun x => positive m (view b x)} (2*m+1) := by
  have h (v : Fin m) : Synthesis interpretation (stage m b)
      {fun x => reaches false none v (view b x) && reaches true none v (view b x)} 1 := by
    have hv (d) : Synthesis interpretation (stage m b) {fun x => reaches d none v (view b x)} 0 :=
      Synthesis.of_mem (Or.inl (Or.inr (Or.inl (view_count _ _ _ _))))
    exact (hv false).and (hv true)
  unfold positive
  refine (Synthesis.forall_mem univ
    (fun (v : Fin m) x => reaches false none v (view b x) && reaches true none v (view b x))
    (fun _ => 1) (fun v _ => h v)).mono Set.Subset.rfl ?_ ?_
  · rw [Set.singleton_subset_iff,Set.mem_singleton_iff]
    funext x
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

lemma label_cost (b : Bool) (r : Fin 6) (v : Fin m) :
    Synthesis interpretation (stage m b) {fun x => label r v (view b x)} 0 :=
  Synthesis.of_mem (Or.inr (Or.inr ⟨(r,v),rfl⟩))

end QGCT.Quantum.Panel
