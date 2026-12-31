module

public import QGCT.Uniform.Detector
public import QGCT.Uniform.Palette
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# A length-by-length nonzero control in E

At every sufficiently large length, use the weight of a word as a
machine index and disagree with that machine. This is an E predicate.
No finite menu of polynomial-time predicates covers even one sufficiently
late length, though the threshold depends on the menu.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Cslib.Complexity.Ladner

namespace QGCT.Uniform.Level

def anti (n : ℕ) : Bool :=
   !decide (runIndexed ((word n).count true) (word n) n = ([eBit true],true))

def diagonal := {x : Word | anti (index x) = true}

theorem diagonal_E : diagonal ∈ E encBits :=
  setOf_index_mem_E_of_computableInPolyTime (sel := anti) (by unfold anti; fun_prop)

def mark (i n : ℕ) := List.replicate i true ++ List.replicate (n-i) false

theorem mark_length {i n : ℕ} (h : i ≤ n) : (mark i n).length = n := by
  simp [mark,Nat.add_sub_of_le h]

theorem defeats_on_mark {L : Set Word} (hL : L ∈ P encBits) :
    ∃ i, ∀ᶠ n in atTop, ¬ (mark i n ∈ diagonal ↔ mark i n ∈ L) := by
  obtain ⟨f,⟨t,_,ht,-,k,State,_,tm,htm⟩,hf⟩ := mem_P.mp hL
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  have hrun (x : Word) : (tm.runFrom (tm.initCfg x) (t x.length)).Halted ∧
      (tm.runFrom (tm.initCfg x) (t x.length)).output = [f x] :=
    ComputesInTimeAndSpace.runFrom_of_le (htm x) le_rfl
  obtain ⟨i,-,hdesc⟩ := exists_index_ge (desc eS eBit tm) 0
  refine ⟨i,?_⟩
  filter_upwards [eventually_ge_atTop i,PolynomiallyBounded.eventually_lt_two_pow ht]
    with n hn ht'
  let x := List.replicate i true ++ List.replicate (n-i) false
  have hl : x.length = n := by simp [x, Nat.add_sub_of_le hn]
  have hc : x.count true = i := by simp [x,List.count_replicate]
  have hb : 2^n ≤ index x + 1 := by
    simpa only [word_index,hl] using two_pow_length_word_le (index x)
  have hi : t x.length ≤ index x := by rw [hl]; omega
  change ¬ (anti (index x) = true ↔ x ∈ L)
  rw [anti,word_index,hc,runIndexed,hdesc,
    universal_desc_of_halted eS tm (t := fun x => t x.length) hrun hi, hf]
  cases f x <;> simp [eBit.injective.eq_iff]

theorem defeats {L : Set Word} (hL : L ∈ P encBits) :
    ∀ᶠ n in atTop, ∃ x : Word, x.length = n ∧ ¬ (x ∈ diagonal ↔ x ∈ L) := by
  obtain ⟨i,hi⟩ := defeats_on_mark hL
  filter_upwards [hi,eventually_ge_atTop i] with n hn h
  exact ⟨mark i n,mark_length h,hn⟩

theorem no_advice : ¬Advice diagonal := by
  rintro ⟨S,hs,hp,h⟩
  obtain ⟨n,hn⟩ := ((eventually_all_finite hs).mpr (fun L hl => defeats (hp hl))).exists
  obtain ⟨L,hl,hL⟩ := h n
  obtain ⟨x,hx,hn'⟩ := hn L hl
  exact hn' (hL x hx)

theorem Detector.control (U : Detector) : essential ((detect diagonal).commutator U.pair) = 1 :=
  U.unit (E_subset_EXP diagonal_E) no_advice

end QGCT.Uniform.Level
