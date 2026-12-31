module

public import QGCT.Gap.TupleProbeGate
public import QGCT.Gap.TupleProbeOutput

/-!
# Charging a gate for new sections and records

Each paid gate is charged the larger of one and its increase
in volume. Input acquisition, forgetting and exchange remain
free. Every such execution gives an ordinary simultaneous
execution on the old data rows, paying for the two records
for every target column.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Probe

open PairTests.Isolation (Static)
open Indicator (pin mark blank mux cofactor active inactive)
open Slices

variable {v : Fin k → BooleanFunction n} {f : BooleanFunction n}
  {U V W : Pool (n+(k+1))} {x y z : BooleanFunction (n+(k+1))}
  {i j : Fin (k+1)} {c t : ℕ}


variable {A B : Multiset (Pool (n+(k+1)))}
  {o : Op} {w : Fin (signature.Arity o) → BooleanFunction (n+(k+1))}

def bill (A : Multiset (Pool (n+(k+1)))) := (A.map fun U => (marks U).card).sum

@[simp] theorem bill_one (U : Pool (n+(k+1))) : bill {U} = (marks U).card := by simp [bill]

@[simp] theorem bill_add (A B : Multiset (Pool (n+(k+1)))) : bill (A+B) = bill A + bill B := by
  simp [bill]

@[simp] theorem bill_copies (U : Pool (n+(k+1))) (N : ℕ) :
    bill (N • {U}) = N*(marks U).card := by
  simp [bill,Multiset.map_nsmul,Multiset.sum_nsmul]

def value (A : Multiset (Pool (n+(k+1)))) := (A.map volume).sum

def meter (u : Move (Pool (n+(k+1)))) : Move (Pool (n+(k+1))) :=
  {u with cost := if u.cost = 0 then 0 else max u.cost (value u.give - value u.take)}

def meters (n k : ℕ) := (rules (n+(k+1))).image (meter (n:=n) (k:=k))

theorem priced (u : Move (Pool (n+(k+1)))) (hu : u ∈ rules (n+(k+1))) :
    Run (meters n k) u.take u.give (meter u).cost :=
  Run.single (meter u) (mem_image_of_mem meter hu)

theorem simple (u : Move (Pool (n+(k+1)))) (hu : u ∈ rules (n+(k+1))) (hc : u.cost = 0) :
    Run (meters n k) u.take u.give 0 := by
  simpa only [meter,hc,↓reduceIte] using priced u hu

theorem read_seed (n k : ℕ) : Run (meters n k) {∅} {inputs (n+(k+1))} 0 :=
  simple (seed _) ((mem_rules _).mpr (Or.inl rfl)) rfl

theorem forget (h : U ⊆ V) : Run (meters n k) {V} {U} 0 :=
  simple (Batch.discard V U) ((mem_rules _).mpr (Or.inr (Or.inl ⟨_,_,h,rfl⟩))) rfl

theorem swap (U V : Pool (n+(k+1))) :
    Run (meters n k) ({U}+{V}) ({U ∪ V}+{U ∩ V}) 0 :=
  simple (exchange U V) ((mem_rules _).mpr (Or.inr (Or.inr (Or.inl ⟨_,_,rfl⟩)))) rfl

def toll (U : Pool (n+(k+1))) (z : BooleanFunction (n+(k+1))) :=
  max 1 (volume (insert z U) - volume U)

@[simp] theorem gate_cost (U : Pool (n+(k+1))) (o : Op)
    (w : Fin (signature.Arity o) → BooleanFunction (n+(k+1))) :
    (meter (Batch.gate U o w)).cost = toll U (applyGate o w) := by
  simp [meter,Batch.gate,toll,value]

theorem issue (hw : ∀ i, w i ∈ U) :
    Run (meters n k) {U} {insert (applyGate o w) U} (toll U (applyGate o w)) := by
  rw [← gate_cost]
  exact priced (Batch.gate U o w)
    ((mem_rules _).mpr (Or.inr (Or.inr (Or.inr ⟨U,o,w,hw,rfl⟩))))

theorem charge (hw : ∀ i, w i ∈ U) :
    ∃ r, Run (rules n) {images U} {images (insert (applyGate o w) U)} r ∧
      r + (marks (insert (applyGate o w) U)).card ≤
        toll U (applyGate o w) + (marks U).card := by
  refine ⟨_,images_step hw,?_⟩
  have := Set.ncard_mono (images_mono (Set.subset_insert (applyGate o w) U))
  unfold toll volume
  omega


def Simulates (u : Move (Pool (n+(k+1)))) :=
  ∃ r, Run (rules n) (u.take.map images) (u.give.map images) r ∧
    r + bill u.give ≤ u.cost + bill u.take

theorem sim_seed (n k : ℕ) : Simulates (meter (n:=n) (k:=k) (seed _)) := by
  simp only [Simulates,meter,seed,Multiset.map_singleton,images_empty,bill_one,
    marks_inputs,marks_empty,card_empty,Nat.add_zero,↓reduceIte]
  exact ⟨0,(seed_run n).trans (discard_run (images_inputs n k)),le_rfl⟩

theorem sim_discard (h : V ⊆ U) : Simulates (meter (Batch.discard U V)) := by
  simp only [Simulates,meter,Batch.discard,Multiset.map_singleton,bill_one,↓reduceIte]
  exact ⟨0,discard_run (images_mono h),Nat.add_le_add_left (card_le_card (marks_mono h)) _⟩

theorem sim_exchange (U V : Pool (n+(k+1))) : Simulates (meter (exchange U V)) := by
  simp only [Simulates,meter,exchange,Multiset.map_singleton,Multiset.map_add,
    images_union,bill_add,bill_one,↓reduceIte]
  have hi : images (U ∩ V) ⊆ images U ∩ images V :=
    Set.subset_inter (images_mono Set.inter_subset_left) (images_mono Set.inter_subset_right)
  exact ⟨0,(exchange_run _ _).trans ((discard_run hi).left _),
    Nat.add_le_add_left (marks_square _ _) _⟩

theorem sim_gate (hw : ∀ i, w i ∈ U) : Simulates (meter (Batch.gate U o w)) := by
  unfold Simulates
  rw [gate_cost]
  simp only [meter,Batch.gate,Multiset.map_singleton,bill_one]
  exact charge hw

theorem simulate_move (u : Move (Pool (n+(k+1)))) (hu : u ∈ meters n k) : Simulates u := by
  rw [meters,mem_image] at hu
  obtain ⟨u,hu,rfl⟩ := hu
  rcases (mem_rules _).mp hu with rfl|⟨U,V,h,rfl⟩|⟨U,V,rfl⟩|⟨U,o,w,hw,rfl⟩
  · exact sim_seed n k
  · exact sim_discard (n:=n) (k:=k) h
  · exact sim_exchange U V
  exact sim_gate (n:=n) (k:=k) (U:=U) (o:=o) (w:=w) hw

end Probe

end QGCT.Gap.Tuple
