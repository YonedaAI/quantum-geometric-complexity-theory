module

public import QGCT.Quantum.ForwardIndex
public import QGCT.Quantum.ArcBounds

/-!
# Communication for a common linear set of controls

An input partition with at most 12m query-side bits contains a table
of (m−4)(m−5)/2 arbitrary bits. This holds after every simultaneous
relabeling of the vertices. If additional bits move to the query side,
at most one table position is lost per moved bit.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits QGCT.BooleanSemantics

namespace QGCT.Quantum

variable {m b : ℕ} {D : Finset (Fin (m*m))}
  {A M B : Type*} [Fintype A] [Fintype M] [Fintype B] [DecidableEq M] [DecidableEq B]

namespace Backbone

def pull (ρ : Perm (Fin m)) (T : Finset (Fin (m*m))) := T.image (relabel ρ).symm

@[simp] lemma mem_pull {ρ : Perm (Fin m)} {T : Finset (Fin (m*m))} {i : Fin (m*m)} :
    i ∈ pull ρ T ↔ relabel ρ i ∈ T := by simp [pull,Equiv.symm_apply_eq]

@[simp] lemma card_pull (ρ : Perm (Fin m)) (T : Finset (Fin (m*m))) :
    (pull ρ T).card = T.card := card_image_of_injective _ (relabel ρ).symm.injective

theorem forward_relabel (hm : 4 < m) (ρ : Perm (Fin m))
    (hd : Disjoint D (pull ρ (controls m))) :
    ArcCut.Embeds D ↥(D ∩ pull ρ (forward m 0)) := by
  let e := relabel ρ
  have hde : Disjoint (D.image e) (controls m) := by
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact disjoint_left.mp hd hi (mem_pull.mpr hj')
  have he : (D ∩ pull ρ (forward m 0)).image e = D.image e ∩ forward m 0 := by
    ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp [e]
  have hcard : Fintype.card ↥(D.image e ∩ forward m 0) =
      Fintype.card ↥(D ∩ pull ρ (forward m 0)) := by
    rw [Fintype.card_coe,Fintype.card_coe,← he,card_image_of_injective _ e.injective]
  obtain ⟨x,y,h⟩ := (forward_index hm hde).reindex (Fintype.equivOfCardEq hcard)
  refine ⟨fun d => x d ∘ e,fun i => y i ∘ e,fun d i => ?_⟩
  rw [← h d i,← invariant ρ (mix D (x d ∘ e) (y i ∘ e)),← mix_transport]
  simp [e,Function.comp_def]

theorem full_forward_index (hm : 4 < m) (ρ : Perm (Fin m)) :
    ArcCut.Embeds (pull ρ (controls m))ᶜ ↥(pull ρ (forward m 0)) := by
  have hsub : pull ρ (forward m 0) ⊆ (pull ρ (controls m))ᶜ := by
    intro i hi
    exact mem_compl.mpr fun h => disjoint_left.mp (controls_disjoint m)
      (mem_pull.mp hi) (mem_pull.mp h)
  have he := forward_relabel hm ρ (D := (pull ρ (controls m))ᶜ) disjoint_compl_left
  rwa [inter_eq_right.mpr hsub] at he

end Backbone

open Backbone

theorem hamiltonian_forward_packing (hm : 4 < m) (ρ : Perm (Fin m))
    {P : SplitProtocol (pull ρ (controls m))ᶜ A M B}
    (hP : P.Exact (splitRelation _ (directedHamiltonian m))) :
    2 ^ (forward m 0).card ≤ min (Fintype.card M ^ 2) (Fintype.card M * Fintype.card B) := by
  obtain ⟨x,y,h⟩ := (full_forward_index hm ρ).restrict
  have hi : Function.Injective (fun d => splitRelation (pull ρ (controls m))ᶜ
      (directedHamiltonian m) (x d)) := by
    intro d e he
    funext i
    exact (h d i).symm.trans ((congrFun he (y i)).trans (h e i))
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,card_pull] using
    hP.row_packing x hi

theorem hamiltonian_forward_qubits (hm : 4 < m) (ρ : Perm (Fin m))
    {P : SplitProtocol (pull ρ (controls m))ᶜ A (BitString b) B}
    (hP : P.Exact (splitRelation _ (directedHamiltonian m))) :
    (m-4)*(m-5) ≤ 4*b := by
  have h := (hamiltonian_forward_packing hm ρ hP).trans (min_le_left _ _)
  simp only [BitString,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← pow_mul] at h
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  have hs : 2*(forward m 0).card = (m-4)*(m-5) := forward_card (k := 0) hm
  omega

theorem hamiltonian_forward_bounded_error (hm : 4 < m) (ρ : Perm (Fin m))
    {P : SplitProtocol (pull ρ (controls m))ᶜ A (BitString b) B}
    (hP : P.ComputesWithError (splitRelation _ (directedHamiltonian m)) (1/3)) :
    (m-4)*(m-5) ≤ 72*b := by
  obtain ⟨x,y,h⟩ := (full_forward_index hm ρ).restrict
  have hb := hP.access_bound x y h
  rw [Fintype.card_coe,card_pull] at hb
  have hs : 2*(forward m 0).card = (m-4)*(m-5) := forward_card (k := 0) hm
  omega

theorem DAGCut.forward_ports {σ : Signature} {C : Circuit σ (m*m) 1}
    {I : Interpretation σ Bool} (K : DAGCut C D) (hc : C.Computes I (single (directedHamiltonian m)))
    (hm : 4 < m) (ρ : Perm (Fin m)) (hd : Disjoint D (pull ρ (controls m)))
    (h0 : K.ports false = ∅) :
    (D ∩ pull ρ (forward m 0)).card ≤ (K.ports true).card := by
  obtain ⟨x,y,h⟩ := (forward_relabel hm ρ hd).restrict
  simpa only [Fintype.card_coe,h0,card_empty,pow_zero,mul_one] using
    (K.index_le hc x y h).trans K.tableBits_le_bandwidth

end QGCT.Quantum
