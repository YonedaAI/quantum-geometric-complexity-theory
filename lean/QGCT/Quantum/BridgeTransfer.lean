module

public import QGCT.Quantum.BridgePadding

/-!
# Moving a small adjacency matrix onto a subset of the ambient vertices
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm Cslib QGCT.BooleanSemantics QGCT.Quantum.Switch

namespace QGCT.Quantum.Bridge

variable {m r : ℕ} {D X : Finset (Fin m)} (e : Fin r ≃ ↥D)

def vertex (i : Fin r) := (e i).val

lemma vertex_inj : Function.Injective (vertex e) := Subtype.val_injective.comp e.injective

lemma vertex_mem (i) : vertex e i ∈ D := (e i).property

lemma names {x : Fin m} (hx : x ∈ D) : ∃ i, vertex e i = x :=
  ⟨e.symm ⟨x,hx⟩,by simp [vertex]⟩

private theorem transport {π : Perm (Fin r)} {ρ : Perm (Fin m)}
    (h : ∀ i, ρ (vertex e i) = vertex e (π i)) (i j : Fin r) :
    ρ.SameCycle (vertex e i) (vertex e j) ↔ π.SameCycle i j := by
  have he (n : ℕ) : (ρ^n) (vertex e i) = vertex e ((π^n) i) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',pow_succ' π,Perm.mul_apply,Perm.mul_apply,ih,h]
  constructor
  · intro h'
    obtain ⟨n,hn⟩ := h'.exists_nat_pow_eq
    have hj := vertex_inj e ((he n).symm.trans hn)
    rw [← hj]
    exact ⟨(n:ℤ),by simp⟩
  intro h'
  obtain ⟨n,hn⟩ := h'.exists_nat_pow_eq
  rw [← hn,← he]
  exact ⟨(n:ℤ),by simp⟩

theorem transfer (G : Graph m) (x : BitString (r*r))
    (hG : ∀ i j, G (vertex e i) (vertex e j) ↔ x (edge i j) = true) :
    Spans D G ↔ directedHamiltonian r x = true := by
  rw [directedHamiltonian_iff]
  constructor
  · rintro ⟨ρ,hρ,ht⟩
    have hc := (mem_cyclesOn.mp hρ).1
    let σ : Perm ↥D := ρ.subtypePerm (fun _ => hc.apply_mem_iff)
    let π := e.symm.permCongr σ
    have he (i) : ρ (vertex e i) = vertex e (π i) := by
      simp [vertex,π,permCongr_apply,σ]
    refine ⟨π,⟨π.bijective.bijOn_univ,?_⟩,?_⟩
    · exact fun i _ j _ => (transport e he i j).mp (hc.2 (vertex_mem _ _) (vertex_mem _ _))
    intro i
    rw [← show edge i (π i) = finProdFinEquiv (i,π i) from rfl,← hG,← he]
    exact ht _ (vertex_mem _ _)
  rintro ⟨π,hπ,ht⟩
  let ρ : Perm (Fin m) := ofSubtype (e.permCongr π)
  have he (i) : ρ (vertex e i) = vertex e (π i) := by
    simp [ρ,vertex,permCongr_apply]
  have fixed (x : Fin m) (hx : x ∉ D) : ρ x = x := ofSubtype_apply_of_not_mem _ hx
  refine ⟨ρ,mem_cyclesOn.mpr ⟨⟨⟨?_,ρ.injective.injOn,?_⟩,?_⟩,fixed⟩,?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := names e hx
    rw [he]
    exact vertex_mem _ _
  · intro x hx
    obtain ⟨i,rfl⟩ := names e hx
    exact ⟨vertex e (π.symm i),vertex_mem _ _,by rw [he,Equiv.apply_symm_apply]⟩
  · intro x hx y hy
    obtain ⟨i,rfl⟩ := names e hx
    obtain ⟨j,rfl⟩ := names e hy
    exact (transport e he i j).mpr (hπ.2 trivial trivial)
  intro x hx
  obtain ⟨i,rfl⟩ := names e hx
  rw [he,hG]
  exact ht _

end QGCT.Quantum.Bridge
