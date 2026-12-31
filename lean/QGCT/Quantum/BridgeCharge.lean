module

public import QGCT.Quantum.BridgeMasks

/-!
# A surcharge for a group of early binary single readers

Replace each selected first gate by its raw coordinate. The new
circuit need only be correct on the promised panels. Every gate
bypassed this way is additional to the three-charge lower bound.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics
open QGCT.Quantum.Components QGCT.Quantum.Scope QGCT.Quantum.Shield

namespace QGCT.Quantum.Bridge

variable {m k : ℕ} {G : Circuit signature (m*m) 1} {S W L : Finset (Fin (m*m))}
    {B : Finset (Fin m)}

def Early (R : Readers G S) (W L : Finset (Fin (m*m))) : Prop :=
  ∀ i ∈ W, ∀ j ∈ L, filteredGate R i < filteredGate R j

lemma control_plan (hc : G.Computes interpretation (single (directedHamiltonian m)))
    (R : Readers G S) (hW : W ⊆ S) (hL : L ⊆ S)
    (hb : ∀ i, Binary (G.program.lines (R.marker i)).op) (ht : Early R W L)
    (hi : Function.Injective R.marker) (ho : ∀ i, Wire.input i ≠ G.outputs 0) :
    ∃ T : Finset (Fin G.size), T.card = W.card ∧
      Plan G id (Enabled W L (defaultBit R)) ∅ T := by
  let gate (i : ↥W) := R.marker ⟨i.val,hW i.property⟩
  have hinj : Function.Injective gate :=
    fun _ _ h => Subtype.ext (congrArg (Subtype.val : ↥S → Fin (m*m)) (hi h))
  refine ⟨univ.image gate,by rw [card_image_of_injective _ hinj];simp,?_,
    fun _ _ => notMem_empty _,?_⟩
  · exact fun _ => Or.inr (fun _ => rfl)
  intro g _
  by_cases hg : g ∈ univ.image gate
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    let t : ↥S := ⟨i.val,hW i.property⟩
    exact Or.inl (Or.inr ⟨.input i.val,Nat.zero_le _,fun _ _ => notMem_empty _,
      fun x hx => transmits hc R t (ho _) (hb _) hL (ht _ i.property) x (hx _ i.property)⟩)
  exact Or.inr ⟨hg,fun _ _ _ => notMem_empty _⟩

theorem charge_in (hk : 0 < k) (hm : 12*cost k+30 ≤ m) (hh : threshold k ≤ m)
    (hc : G.Computes interpretation (single (directedHamiltonian m)))
    (R : Readers G S) (hS : S ⊆ arcInputs m) (hs : 1 < S.card)
    (hb : ∀ i, Binary (G.program.lines (R.marker i)).op)
    (hW : W ⊆ S) (hw : W ⊆ internal B) (hL : L ⊆ S)
    (ht : Early R W L) (hl : Room B L (capacity (cost k))) :
    3*k*(m*(m-1))+(k+257)*W.card ≤ (k+257)*(G.size+2)+196*(m*(m-1)) := by
  have hr : Resilient (directedHamiltonian m) S 1 :=
    fun i hi => hamiltonian_resilient (by omega) i (hS hi)
  obtain ⟨o,ho⟩ := Unbranched.output_gate hc hr hs
  have hi := R.marker_injective hc hr hs
  obtain ⟨T,hT,hp⟩ := control_plan hc R hW hL hb ht hi (by simp [ho])
  obtain ⟨C,f,hf,hg,he⟩ := hp.rebuild
  let z : BitString (m*m) := fun _ => false
  have hfaith : Faithful f ∅ z W L (defaultBit R) := by
    intro x hx
    have hm' : mix ∅ z x = x := by funext; simp [mix]
    rw [problem,hm']
    rw [hm'] at hx
    exact (he x hx).symm.trans (congrFun (hc x) 0)
  have hpan := hfaith.panels_in (by simpa [free] using hW.trans hS) hw
    (empty_subset _) hl
  have hE : m*m ≤ 2*(free (m:=m) ∅).card := half_free (by simp [vertices];omega)
  have h := hpan.rate hk hh hm hE hf
  simp only [free,sdiff_empty,card_arcInputs] at h
  rw [hT] at hg
  linarith only [h,Nat.mul_le_mul_left (k+257) hg]

theorem charge (hk : 0 < k) (hm : 12*cost k+30 ≤ m) (hh : threshold k ≤ m)
    (hc : G.Computes interpretation (single (directedHamiltonian m)))
    (R : Readers G S) (hS : S ⊆ arcInputs m) (hs : 1 < S.card)
    (hb : ∀ i, Binary (G.program.lines (R.marker i)).op)
    (hW : W ⊆ S) (hw : W ⊆ internal B) (hL : L ⊆ S)
    (ht : Early R W L) (hl : 2*(B.card+capacity (cost k))*m < L.card) :
    3*k*(m*(m-1))+(k+257)*W.card ≤ (k+257)*(G.size+2)+196*(m*(m-1)) :=
  charge_in hk hm hh hc R hS hs hb hW hw hL ht (Room.of_count (hL.trans hS) hl)

end QGCT.Quantum.Bridge
