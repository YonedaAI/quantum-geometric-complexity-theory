module

public import QGCT.Gap.PairRigidStrict
public import QGCT.Gap.PairBounds

/-!
# A whole gate of amortized saving on a singleton

The disjunction on two blocks is a single Boolean output
of unrestricted complexity exactly 21. Its two-copy cost
is at most 40. A disjunction on three blocks also has
a strict gap. Negations and constants remain available
in the ordinary and simultaneous models.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {p : Program signature (m*7) k}

theorem binary_strict (hm : 0 < m) (hf : target m ∈ available interpretation p) :
    10*m ≤ p.cost Cslib.Circuits.Boolean.binaryCost := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨P,ht,hc,_⟩ := signed_net hm hf
  have hh := strict_network (I:=Fin m) finProdFinEquiv ht
  rw [Fintype.card_fin] at hh
  rw [show binaryCost = Cslib.Circuits.Boolean.binaryCost by funext o; cases o <;> rfl] at hc
  omega

theorem paid_strict (hm : 0 < m) (hf : target m ∈ available interpretation p) :
    10*m + p.cost notCost ≤ k := by
  have h := binary_strict hm hf
  have hs := p.cost_binaryCost_add_notCost
  have hn := p.cost_nonconstantCost_le
  omega

theorem ordinary_strict (hm : 2 ≤ m) :
    10*m + 1 ≤ complexity interpretation (Cslib.Circuits.single (target m)) := by
  apply le_complexity_iff.mpr
  intro C hC
  have hf : target m ∈ available interpretation C.program :=
    ⟨C.outputs 0,funext fun x => congrFun (hC x) 0⟩
  have h : 0 < m := by omega
  change 10*m + 1 ≤ C.size
  by_cases hn : C.program.cost notCost = 0
  · have hh := positive_lower h hf hn
    have hc := binary_upper C.program
    omega
  have he := paid_strict h hf
  omega

theorem target_one : target 1 = seven := by
  have he (i : Fin 1) (u : Vertex) : layout 1 (i,u) = u := by
    fin_cases i
    exact Fin.ext (by simp [layout,finProdFinEquiv])
  funext x
  simp [target,combined,he]

theorem seven_binary_strict {q : Program signature 7 k} (hf : seven ∈ available interpretation q) :
    10 ≤ q.cost Cslib.Circuits.Boolean.binaryCost :=
  binary_strict (m:=1) (by decide) (p:=q) (by rw [target_one]; exact hf)

theorem strict_two :
    complexity interpretation (Cslib.Circuits.single (target 2)) = 21 ∧
    (∀ N, batchCost {target 2} N + 2*(N/2) ≤ 21*N) ∧
    batchCost {target 2} 2 ≤ 40 ∧ maximumPrice {target 2} ≤ 20 := by
  have ht := target_batch (m:=2) (by decide)
  refine ⟨le_antisymm (target_upper (m:=2) (by decide)) (ordinary_strict (m:=2) (by decide)),
    fun N => ?_,?_,?_⟩
  · rw [mul_comm 21 N]
    exact ht N
  · have := ht 2
    omega
  have hh := target_price (m:=2) (by decide)
  norm_num at hh
  exact hh

theorem strict_three :
    31 ≤ complexity interpretation (Cslib.Circuits.single (target 3)) ∧
    batchCost {target 3} 2 ≤ 61 ∧
    maximumPrice {target 3} ≤ 61/2 ∧
    maximumPrice {target 3} < (complexity interpretation
      (Cslib.Circuits.single (target 3)):ℝ) := by
  have hh := ordinary_strict (m:=3) (by decide)
  have hp := target_price (m:=3) (by decide)
  norm_num at hh hp
  refine ⟨hh,?_,hp,?_⟩
  · have := target_batch (m:=3) (by decide) 2
    omega
  have hc : (31:ℝ) ≤ complexity interpretation (Cslib.Circuits.single (target 3)) := by
    exact_mod_cast hh
  linarith only [hc,hp]

theorem matching_requires (hm : 0 < m) (hf : target m ∈ available interpretation p)
    (he : 2*k ≤ batchCost {target m} 2) :
    0 < p.cost notCost ∧ 2*p.cost notCost + 2 ≤ m ∧ 4 ≤ m := by
  have hu := target_batch hm 2
  have hv := paid_strict hm hf
  have hh := (cheap_shape hm hf he).1
  omega

end QGCT.Gap.PairTests
