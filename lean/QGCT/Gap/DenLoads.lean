module

public import QGCT.Gap.DenLists

/-!
# Pair capacities are exactly the edge and vertex-color bounds

Only two types of helper pairs can occur. The two endpoints
of an edge see all the colors assigned to that edge. A vertex
and a color see that color on all incident edges.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {A F G : Family n} {T : Triple n} {D : Pair n} {w : Triple n → ℕ}

variable {V E : Type} [Fintype E]

namespace Graph

variable (G : Graph n V E)

def read (w : Triple n → ℕ) (e : E) (c : Color) :=
  if G.allowed e c then w (G.request (e,c)) else 0

def row (u : E → Color → ℕ) (e : E) := ∑ c, u e c

def port (u : E → Color → ℕ) (x : V) (c : Color) :=
  ∑ e, if G.adjacent x e then u e c else 0

def Supported (u : E → Color → ℕ) := ∀ e c, ¬ G.allowed e c → u e c = 0

omit [Fintype E] in
theorem read_support (w : Triple n → ℕ) : G.Supported (G.read w) :=
  fun e c h => by simp [read,h]

omit [Fintype E] in
theorem read_surjective (u : E → Color → ℕ) (hu : G.Supported u) :
    ∃ w, G.read w = u := by
  refine ⟨Function.extend G.request (fun i => u i.1 i.2) (fun _ => 0),?_⟩
  funext e c
  rw [read,G.request_injective.extend_apply]
  split
  · rfl
  exact (hu _ _ ‹_›).symm

theorem total (w : Triple n → ℕ) : ∑ T ∈ G.family, w T = ∑ e, row (G.read w) e := by
  rw [G.family_eq,sum_image (G.request_injective.injOn),sum_filter,Fintype.sum_prod_type]
  rfl

theorem load (w : Triple n → ℕ) (D : Pair n) :
    pairLoad G.family w D = ∑ e, ∑ c, if Hit (G.request (e,c)) D then G.read w e c else 0 := by
  rw [pairLoad,G.family_eq,sum_image G.request_injective.injOn,sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => sum_congr rfl fun c _ => ?_
  simp only [read]
  split_ifs <;> rfl

theorem load_stem (w : Triple n → ℕ) (e : E) :
    pairLoad G.family w (G.stem e) = row (G.read w) e := by
  rw [G.load]
  simp only [G.hit_stem]
  rw [sum_comm]
  simp [row]

theorem load_spoke (w : Triple n → ℕ) (x : V) (c : Color) :
    pairLoad G.family w (G.spoke x c) = G.port (G.read w) x c := by
  rw [G.load,port]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : G.adjacent x e <;> simp [G.hit_spoke,he]

theorem bound_iff (w : Triple n → ℕ) :
    Capacity G.family b w ↔
      (∀ e, row (G.read w) e ≤ b) ∧ (∀ x c, G.port (G.read w) x c ≤ b) := by
  constructor
  · intro h
    exact ⟨fun e => by rw [← G.load_stem]; exact h _,
      fun x c => by rw [← G.load_spoke]; exact h _⟩
  rintro ⟨he,hc⟩ D
  rcases G.pair_cases D with ⟨e,rfl⟩|⟨x,c,rfl⟩|hn
  · rw [G.load_stem]; exact he _
  · rw [G.load_spoke]; exact hc _ _
  have hz : pairLoad G.family w D = 0 := sum_eq_zero fun T ht => ite_eq_right (hn T ht)
  rw [hz]
  exact Nat.zero_le _

def size := G.family.card + Fintype.card E

theorem upper : poolCost (outputs G.family) ≤ G.size := by
  let u : Pairs n := ∑ e, ({G.stem e} : Pairs n)
  have hu : Covers G.family 1 u := by
    intro T ht
    obtain ⟨e,c,_,rfl⟩ := G.mem_family.mp ht
    apply Nat.succ_le_of_lt
    apply Multiset.countP_pos.mpr
    exact ⟨G.stem e,Multiset.mem_sum.mpr ⟨e,mem_univ _,by simp⟩,
      (G.hit_stem _ _ _).mpr rfl⟩
  simpa [batchCost_one,size,u,Multiset.card_sum] using hu.upper

end Graph

end QGCT.Gap.Cover.Separate.Lists
