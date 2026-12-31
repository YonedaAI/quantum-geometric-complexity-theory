module

public import QGCT.Quantum.BridgeDensity

/-!
# Keeping the initial binary-gate count in the three-charge argument

The per-round accounting conserves any preexisting slack. This
retains the cost of all the original unary and constant gates even
if none remains live by the time the walk analysis is applied.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Scope
open QGCT.Quantum.Shield

namespace QGCT.Quantum.Guard.Chart

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    (D : Chart C A)

lemma conserve (hb : D.Bound P) :
    ∃ F : Chart C A, F.binary.card + 3*D.active.card ≤ D.binary.card + 3*F.active.card ∧ F.Bound (3*(P+2)) ∧
      D.remainder + 15*F.population ≤ 15*D.population + 1 := by
  obtain ⟨T,hT,hsep,ht⟩ := D.thin_pack (D.thin.erase D.out) (erase_subset _ _)
  obtain ⟨S,hS,z,hs,hdrop⟩ := D.triple_pack
  have hthin : D.thin.card ≤ 3*T.card + 1 := by
    by_cases ho : D.out ∈ D.thin
    · rw [card_erase_of_mem ho] at ht
      omega
    rw [erase_eq_of_notMem ho] at ht
    omega
  by_cases h : S.card ≤ T.card
  · let F := (D.passThrough hsep).apply
    have hl : F.live.card + T.card = D.live.card :=
      D.bypass_live hsep (fun h' => (mem_erase.mp (hT h')).1 rfl)
    have ha : F.active = D.active := rfl
    have hc : F.binary.card ≤ D.binary.card := card_le_card (Update.binary _)
    refine ⟨F,?_,fun g => (D.bypass_bound hsep hb g).trans (by omega),?_⟩
    · rw [ha]
      omega
    unfold remainder population
    rw [ha]
    omega
  let F := D.simplify hS z
  have hc : F.binary.card + 3*S.card ≤ D.binary.card := hdrop hS
  have ha : F.active.card + S.card = D.active.card := card_sdiff_add_card_eq_card hS
  have hl : F.live.card ≤ D.live.card := card_le_card sdiff_subset
  refine ⟨F,?_,D.simplify_bound hS z hb,?_⟩
  · omega
  unfold remainder population
  omega

theorem conserve_until (hb : D.Bound P) (k : ℕ) :
    ∃ F : Chart C A, F.binary.card + 3*D.active.card ≤ D.binary.card + 3*F.active.card ∧
      F.Bound (radius k P) ∧ k*F.remainder ≤ 15*D.population + k := by
  induction k generalizing P D with
  | zero => exact ⟨D,le_rfl,hb,by simp⟩
  | succ k ih =>
    obtain ⟨E,he,he',h₁⟩ := D.conserve hb
    obtain ⟨F,hf,hf',h₂⟩ := ih E he'
    by_cases h : D.remainder ≤ F.remainder
    · refine ⟨D,le_rfl,fun g => (hb g).trans (radius_le _ _),?_⟩
      have := Nat.mul_le_mul_left k h
      rw [Nat.succ_mul]
      omega
    refine ⟨F,by omega,hf',?_⟩
    rw [Nat.succ_mul]
    omega

open Masks.Anchor.Cut (amount)

theorem conserve_bound {m : ℕ} {G : Circuit signature (m*m) 1}
    {E : Finset (Fin (m*m))} {f : BooleanFunction (m*m)}
    (D : Chart G E) (hk : 0 < k) (hc : G.Computes interpretation (single f))
    (hp : Panels f E (cost k)) (hE : cost k+8*m+1 < E.card)
    (hb : D.Bound 0) :
    3*k*D.active.card ≤ k*D.binary.card+257*G.size+195*E.card+27*k+k*loss k m := by
  obtain ⟨F,he,hb',hr⟩ := D.conserve_until hb k
  have h := hp.resilient hE
  obtain ⟨R⟩ := F.masks (k:=k) hb' hc (h.mono (by unfold cost amount;omega))
  obtain ⟨Z⟩ := R.anchor hk
  obtain ⟨K⟩ := Z.cut hk
  have hm := K.all_kept hb' hc h
  have h₁ := K.label_cost hm (η:=loss k m)
    (hp.readout (K.readout hm hc) ((F.labels_sub k).trans F.sub)
      (fun _ hi => (K.assignment_card hb' hi).trans (by unfold cost amount; omega))
      (fun i _ => K.ties_card hm i))
  have h₂ : F.live.card ≤ F.binary.card + F.remainder := by
    have := F.thin_card
    unfold remainder
    omega
  have h₃ : D.population ≤ G.size+E.card := Nat.add_le_add D.live_le (card_le_card D.sub)
  linarith only [h₁,h₃,Nat.mul_le_mul_left k h₂,Nat.mul_le_mul_left k he,
    Nat.mul_le_mul_left k (F.labels_card k),F.cost_bound k,hr]

end QGCT.Quantum.Guard.Chart

namespace QGCT.Quantum.Bridge

open Guard.Chart.Masks.Anchor.Cut (amount)
open QGCT.BooleanSemantics

variable {m k : ℕ} {G : Circuit signature (m*m) 1}

/-- All gates other than binary AND and OR gates. -/
def unary (G : Circuit signature (m*m) 1) : Finset (Fin G.size) :=
  univ.filter fun g => signature.Arity (G.program.lines g).op < 2

private lemma disjoint_binary {op : Op} {n : ℕ} (v : Fin (signature.Arity op) → Wire n G.size)
    (h : (Guard.primitive op v).binary = true) : ¬signature.Arity op < 2 := by
  cases op <;> simp [Guard.primitive,Guard.Form.binary] at h <;> decide

theorem nonbinary (hk : 0 < k) (hm : 12*cost k+30 ≤ m) (hh : threshold k ≤ m)
    (hc : G.Computes interpretation (single (directedHamiltonian m))) :
    3*k*(m*(m-1))+k*(unary G).card ≤ (k+257)*G.size+196*(m*(m-1)) := by
  have hp : Panels (directedHamiltonian m) (arcInputs m) (cost k) := by
    have heq : Shield.problem (m:=m) ∅ (fun _ => false) = directedHamiltonian m := by
      funext x
      rw [Shield.problem,show mix ∅ (fun _ => false) x = x by funext; simp [mix]]
    simpa [free,heq] using restricted (m:=m) (k:=cost k) ∅ (fun _ => false)
      (by simpa [vertices])
  have he : cost k+8*m+1 < (arcInputs m).card := by
    simpa [free] using free_large (m:=m) (k:=cost k) ∅ (by simpa [vertices])
  obtain ⟨o,ho⟩ := Unbranched.output_gate hc (hp.resilient he |>.mono (by unfold cost amount;omega))
    (by omega)
  let D := Guard.initial (arcInputs m) o ho
  have hdis : Disjoint D.binary (unary G) := by
    apply disjoint_left.mpr
    intro g hu hv
    exact disjoint_binary (G:=G) (G.program.lines g).wires (D.mem_binary.mp hu)
      (mem_filter.mp hv).2
  have hcard : D.binary.card+(unary G).card ≤ G.size := by
    rw [← card_union_of_disjoint hdis]
    simpa only [Fintype.card_fin] using card_le_univ (D.binary ∪ unary G)
  have h := D.conserve_bound hk hc hp he (fun _ => card_empty.le)
  have ha : D.active = arcInputs m := rfl
  have ht := Nat.mul_le_mul_left (2*(27*k+k*(8*cost k+3^(k*k)))) (show 1 ≤ m by omega)
  have hb := Nat.mul_le_mul_right m hh
  have hE := half_free (T:=∅) (m:=m) (by simp [vertices];omega)
  simp only [free,sdiff_empty,card_arcInputs] at hE
  rw [ha,card_arcInputs] at h
  unfold threshold Shield.loss at hb
  unfold Shield.loss at h
  linarith only [ht,hb,hE,h,Nat.mul_le_mul_left k hcard]

end QGCT.Quantum.Bridge
