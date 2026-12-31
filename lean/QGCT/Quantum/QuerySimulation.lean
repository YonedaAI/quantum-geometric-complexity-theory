module

public import QGCT.Quantum.QuerySensitivity

/-!
# Reading the support of a Boolean DAG

We implement an exact query algorithm on basis states. A permutation after each
XOR call stores the target bit in a fresh workspace cell and advances the address.
A fixed final projector tests the function on the stored bits. In the query model
the projector is free. Its implementation cost is not a circuit-size upper bound.
-/

@[expose] public section

noncomputable section

open Finset
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.QueryComplexity
open Cslib.Quantum (ket norm_ket measureProb_ket)

namespace QGCT.Quantum

variable {n : ℕ}

/-- Swap target with memory cell `i`, and swap addresses `i` and `j`.
This is a permutation on the entire basis, even off the intended trajectory. -/
def storeAndAdvance (i j : Fin n) : Equiv.Perm ((Fin n × BitString n) × Bool) where
  toFun u := ((Equiv.swap i j u.1.1, Function.update u.1.2 i u.2), u.1.2 i)
  invFun u := ((Equiv.swap i j u.1.1, Function.update u.1.2 i u.2), u.1.2 i)
  left_inv := by rintro ⟨⟨a, x⟩, b⟩; simp [Function.update_idem]
  right_inv := by rintro ⟨⟨a, x⟩, b⟩; simp [Function.update_idem]

/-- Unitary implementation of one storage step. -/
def storeGate (i j : Fin n) :
    QuerySpace (Fin n) (BitString n) ≃ₗᵢ[ℂ] QuerySpace (Fin n) (BitString n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (storeAndAdvance i j)

lemma storeGate_after_query (i j : Fin n) (x y : BitString n) (hy : y i = false) :
    storeGate i j (bitOracle (BitString n) x (ket ((i, y), false))) =
      ket ((j, Function.update y i (x i)), false) := by
  rw [bitOracle, flagUnitary, ket, EuclideanSpace.piLpCongrLeft_single, storeGate,
    EuclideanSpace.piLpCongrLeft_single]
  change EuclideanSpace.single
    ((Equiv.swap i j i, Function.update y i (false ^^ x i)), y i) (1 : ℂ) = _
  rw [Equiv.swap_apply_left, Bool.false_xor, hy]
  rfl

variable [NeZero n]

/-- Enumerate the supporting addresses once. After the last query the address
is reset to zero, which is why the query space assumes a nonempty address type. -/
def readAddress (S : Finset (Fin n)) (t : ℕ) : Fin n :=
  if ht : t < S.card then S.orderEmbOfFin rfl ⟨t, ht⟩ else 0

def readPrefix (S : Finset (Fin n)) (t : ℕ) : Finset (Fin n) :=
  (range t).image (readAddress S)

lemma readAddress_fresh (S : Finset (Fin n)) {t : ℕ} (ht : t < S.card) :
    readAddress S t ∉ readPrefix S t := by
  intro h
  obtain ⟨u, hu, he⟩ := mem_image.mp h
  have hut := mem_range.mp hu
  simp only [readAddress, ht, hut.trans ht, dite_true] at he
  have he' := congrArg Fin.val ((S.orderEmbOfFin rfl).injective he)
  exact hut.ne he'

lemma readPrefix_full (S : Finset (Fin n)) : readPrefix S S.card = S := by
  ext i
  constructor
  · intro hi
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hi
    rw [readAddress, dite_eq_left (mem_range.mp ht)]
    exact S.orderEmbOfFin_mem _ _
  · intro hi
    have h : i ∈ Set.range (S.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hi
    obtain ⟨t, rfl⟩ := h
    exact mem_image.mpr ⟨t.val, mem_range.mpr t.isLt, by simp [readAddress, t.isLt]⟩

/-- Workspace after reading exactly the indicated prefix. -/
def partialInput (S : Finset (Fin n)) (x : BitString n) (t : ℕ) : BitString n :=
  fun i => if i ∈ readPrefix S t then x i else false

lemma partialInput_succ (S : Finset (Fin n)) (x : BitString n) (t : ℕ) :
    partialInput S x (t + 1) = Function.update (partialInput S x t) (readAddress S t)
      (x (readAddress S t)) := by
  funext i
  by_cases h : i = readAddress S t <;>
    simp [partialInput, readPrefix, range_add_one, h]

/-- Read a fixed input subset, then apply a fixed diagonal projector to memory. -/
def readAlgorithm (f : BooleanFunction n) (S : Finset (Fin n)) : BitAlgorithm n (BitString n) where
  start := ket ((readAddress S 0, fun _ => false), false)
  start_unit := norm_ket _
  gates t := storeGate (readAddress S t) (readAddress S (t + 1))
  effect := select fun u => f u.1.2
  symmetric := (select_projection _).isSymmetric
  bounded := select_isEffect _

/-- Exact trajectory, including the target reset after every oracle call. -/
theorem readAlgorithm_run (f : BooleanFunction n) (S : Finset (Fin n)) (x : BitString n)
    (t : ℕ) (ht : t ≤ S.card) :
    queryRun (readAlgorithm f S).start (readAlgorithm f S).gates (bitOracle (BitString n) x) t =
      ket ((readAddress S t, partialInput S x t), false) := by
  induction t with
  | zero =>
    have h : partialInput S x 0 = (fun _ => false) := by funext i; simp [partialInput, readPrefix]
    rw [h]
    rfl
  | succ t ih =>
    rw [queryRun, ih (by omega), partialInput_succ]
    exact storeGate_after_query _ _ _ _ (by simp [partialInput, readAddress_fresh S ht])

/-- Exact acceptance probability when `S` determines the function. -/
theorem readAlgorithm_exact (f : BooleanFunction n) (S : Finset (Fin n))
    (hS : DependsOn f (S : Set (Fin n))) (x : BitString n) :
    (readAlgorithm f S).accept S.card x = if f x then 1 else 0 := by
  have he : f (partialInput S x S.card) = f x := by
    apply hS
    intro i hi
    simp [partialInput, readPrefix_full, show i ∈ S from hi]
  rw [BitAlgorithm.accept, readAlgorithm_run _ _ _ _ le_rfl]
  change prob (select fun u : (Fin n × BitString n) × Bool => f u.1.2) _ = _
  rw [prob_select_eq_measureProb, measureProb_ket]
  simp [he]

theorem readAlgorithm_computes (f : BooleanFunction n) (S : Finset (Fin n))
    (hS : DependsOn f (S : Set (Fin n))) : (readAlgorithm f S).Computes S.card f := by
  intro x
  rw [readAlgorithm_exact f S hS x]
  cases f x <;> norm_num

/-- An arbitrary finite workspace is allowed. There are no advice states
depending on the chosen input. -/
def HasBitAlgorithm (f : BooleanFunction n) (T : ℕ) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (B : BitAlgorithm n Z), B.Computes T f

theorem exists_bit_algorithm (f : BooleanFunction n) : ∃ T, HasBitAlgorithm f T := by
  refine ⟨_, BitString n, inferInstance, readAlgorithm f univ, readAlgorithm_computes _ _ ?_⟩
  intro x y h
  exact congrArg f (funext fun i => h i (mem_univ _))

/-- Minimum bounded-error query count for original input bits. -/
def minimumBitQueries (f : BooleanFunction n) : ℕ := by
  classical
  exact Nat.find (exists_bit_algorithm f)

theorem minimumBitQueries_spec (f : BooleanFunction n) :
    HasBitAlgorithm f (minimumBitQueries f) := by
  classical
  exact Nat.find_spec (exists_bit_algorithm f)

theorem minimumBitQueries_le {f : BooleanFunction n} {T : ℕ} (h : HasBitAlgorithm f T) :
    minimumBitQueries f ≤ T := by
  classical
  exact Nat.find_min' (exists_bit_algorithm f) h

theorem minimumBitQueries_le_support (f : BooleanFunction n) (S : Finset (Fin n))
    (hS : DependsOn f (S : Set (Fin n))) : minimumBitQueries f ≤ S.card :=
  minimumBitQueries_le ⟨BitString n, inferInstance, readAlgorithm f S, readAlgorithm_computes f S hS⟩

theorem blockSensitivity_le_queries (f : BooleanFunction n) :
    blockSensitivity f ≤ 36 * minimumBitQueries f ^ 2 := by
  obtain ⟨Z, inst, B, h⟩ := minimumBitQueries_spec f
  exact h.blockSensitivity_le

/-- Reading all supporting inputs costs at most one query per binary gate,
plus one. This counts neither internal gates nor the final measurement. -/
theorem minimumBitQueries_le_circuit (f : BooleanFunction n)
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f)) :
    minimumBitQueries f ≤ 1 + c.program.cost binaryCost := by
  refine (minimumBitQueries_le_support f c.inputSupport ?_).trans
    c.card_inputSupport_le_cost_binaryCost
  intro x y h
  exact congrFun (hc.dependsOn h) 0

/-- A lower bound on the minimum number of input queries transfers to
minimum DAG size with the single free-wire correction. -/
theorem minimumBitQueries_le_one_add_complexity (f : BooleanFunction n) :
    minimumBitQueries f ≤ 1 + complexity interpretation (single f) := by
  obtain ⟨c, hc, hs⟩ := exists_computes_size_eq_complexity
    (I := interpretation) (f := single f)
  rw [← hs]
  exact (minimumBitQueries_le_circuit f c hc).trans (Nat.add_le_add_left c.program.cost_binaryCost_le 1)

/-- Even with unrestricted circuit size, a query algorithm can always read the
whole explicit input. Hence a query-only lower bound is capped by input length. -/
theorem minimumBitQueries_le_length (f : BooleanFunction n) : minimumBitQueries f ≤ n := by
  have h : DependsOn f ((univ : Finset (Fin n)) : Set (Fin n)) := by
    intro x y h
    exact congrArg f (funext fun i => h i (mem_univ _))
  simpa using minimumBitQueries_le_support f univ h

/-- Consequence for a sensitive input, explicitly through the quantum query
lower bound. The direct certificate argument in `QuerySensitivity` is stronger. -/
theorem sensitive_input_via_queries (f : BooleanFunction n) (x : BitString n) :
    BitString.sensitivityAt f x ≤ 36 * (1 + complexity interpretation (single f)) ^ 2 := by
  calc
    _ ≤ blockSensitivity f := (sensitivityAt_le_blockSensitivityAt f x).trans
      (blockSensitivityAt_le_blockSensitivity f x)
    _ ≤ 36 * minimumBitQueries f ^ 2 := blockSensitivity_le_queries f
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (minimumBitQueries_le_one_add_complexity f) 2)

end QGCT.Quantum
