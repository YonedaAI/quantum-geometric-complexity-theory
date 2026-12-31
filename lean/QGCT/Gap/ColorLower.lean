module

public import QGCT.Gap.ColorTally

/-!
# Saved gates force a multicoloring, even with a reserve

Every final target requires one unit of activation and two
charges on every test path. From the total activation record
choose N stable sets. Each vertex can be absent at most c−2N
times. Thus the saving 3N−c is a feasible color multiplicity.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Fan

variable {V : Type} {G : V → V → Prop} {n c N d : ℕ} {S : Pool n}
  {A B Z : Multiset (Pool n)}

namespace Diagram

variable (D : Diagram G n)

theorem move {a : Move (Pool n)} (ha : a ∈ invariantRules n 2) :
    D.Tally a.take a.give a.cost := by
  rcases (mem_profileRules _).mp ha with ⟨m,hm,rfl⟩ | ⟨T,f,hf,rfl⟩
  · rcases (mem_rules _).mp hm with rfl | ⟨U,T,hs,rfl⟩ | ⟨U,T,rfl⟩ | ⟨U,o,v,hv,rfl⟩
    · apply D.free
      · simp [scaleMove,seed,activation,initial_inputs]
      intro i
      simp [scaleMove,seed,Fan.charge,drops_free (D.path i).chain (initial_inputs n).2]
    · apply D.free
      · simpa only [scaleMove,Batch.discard,mass_single] using activation_mono 2 hs
      intro i
      simpa only [scaleMove,Batch.discard,mass_single] using Fan.charge_mono (D.path i) hs
    · apply D.free
      · simpa only [scaleMove,exchange,mass_single,mass_add] using activation_square 2 U T
      intro i
      simpa only [scaleMove,exchange,mass_single,mass_add] using Fan.charge_square (D.path i) U T
    exact D.gate_tally U o v hv
  have ht := Set.insert_subset hf (hull_extensive 2 T)
  apply D.free
  · have hh := activation_mono 2 ht
    simpa only [hiddenMove,mass_single,activation,initial_hull] using hh
  intro i
  have hh := Fan.charge_mono (D.path i) ht
  simpa only [hiddenMove,mass_single,Fan.charge,drops_hull] using hh

theorem run (h : Run (invariantRules n 2) A B c) : D.Tally A B c := by
  induction h with
  | refl => exact D.free le_rfl (fun _ => le_rfl)
  | cons m hm Z _ ih => exact ((D.move hm).right Z).trans ih

def Full (S : Pool n) : Prop := ¬ initial S ∧ ∀ v, Fan.charge (D.path v) S = 2

theorem lower (hs : D.Full S)
    (h : Run (invariantRules n 2) (Z+N • {∅}) (Z+N • {S}) c) (hc : c+d ≤ 3*N) :
    Coloring G N d := by
  obtain ⟨A,ha,he,hp⟩ := D.run h
  have hz : initial (∅ : Pool n) := initial_subset (Set.empty_subset _) (initial_inputs n)
  simp only [mass_add,mass_smul,mass_single,activation,hs.1,hz,ite_true,ite_false] at he
  obtain ⟨B,hb,hr⟩ := take_card A (show N ≤ A.card by omega)
  refine ⟨B,hr,fun _ h => ha _ (Multiset.mem_of_le hb h),?_⟩
  intro v
  have hw : Fan.charge (D.path v) ∅ = 0 := by
    rw [Fan.charge,drops_free (D.path v).chain hz.2]
    rfl
  have hu := hp v
  simp only [mass_add,mass_smul,mass_single,hw,hs.2 v] at hu
  have hm := mass_mono (absent v) hb
  have := total v B
  omega

theorem necessary (hs : D.Full S) (hc : invariantCost 2 S N + d ≤ 3*N) :
    Coloring G N d := by
  apply D.lower hs (Z := 0) _ hc
  rw [zero_add,zero_add]
  exact cost_spec (profile_access n 2 1 0) S N

end Diagram

end QGCT.Gap.Slices.Colors
