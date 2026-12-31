module

public import QGCT.Gap.BackgroundSigns
public import QGCT.Gap.MarginsPacking
public import QGCT.Gap.ExactBudget

/-!
# Free negative literals do not lower the cost of triple disjunctions

Neither polarity of an input can witness any requested
triple. Thus all the usual lower charges start at zero,
and the integral optimal prices can always be chosen to
vanish on the initial literal pool.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Polarity

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {A F G : Family n} {T : Triple n} {D : Pair n} {w : Triple n → ℕ}

open Library.Background (relative relative_le relative_spec)
open Library.Background.Polarity Slices.Cut
variable {I J : Finset (Fin n)} {R : ℕ}

theorem no_negative (T : Triple n) (i : Fin n) : ¬ Witnesses T (Library.Tournament.negwire i) := by
  rintro (h|h|h)
  · have hh := h.1
    simp [Library.Tournament.negwire,blank] at hh
  · have hh := h.1 _ (target_full T)
    simp [Library.Tournament.negwire,full] at hh
  have he : target T = fun x => x i := by
    funext x
    have he : (!(x i)) = !(target T x) := congrFun h x
    simpa using congrArg Bool.not he.symm
  exact target_not_input T ⟨i,he.symm⟩

theorem start_misses (I : Finset (Fin n)) (T : Triple n) : ¬ Present T (initial I) := by
  rintro ⟨f,hf,he⟩
  rcases hf with hf | hf
  · exact no_input_witness T hf he
  obtain ⟨i,_,rfl⟩ := source_iff.mp hf
  exact no_negative T i he

theorem start_hits (I : Finset (Fin n)) (T : Triple n) : hits T {initial I} = 0 :=
  by simp [start_misses]

theorem start_total (I : Finset (Fin n)) (F : Family n) : total F {initial I} = 0 := by
  have hh (T : Triple n) : target T ∉ initial I :=
    fun he => start_misses I T ⟨_,he,target_witnesses T⟩
  simp [total,hh]

theorem start_free (I : Finset (Fin n)) (hw : Capacity F b w) :
    hw.price.value (initial I) = 0 := by
  change valuation F b w {initial I} = 0
  simp only [valuation,start_total,start_hits,mul_zero,sum_const_zero,zero_add]

theorem free_price (I : Finset (Fin n)) (p : SubmodPrice n b) (F : Family n) :
    ∃ q : SubmodPrice n b, q.value (initial I) = 0 ∧
      p.value (outputs F) ≤ q.value (outputs F) := by
  obtain ⟨_,h,he⟩ := packing_price p F
  exact ⟨h.price,start_free _ h,he⟩

theorem free_cost (I : Finset (Fin n)) (F : Family n) (R N : ℕ) :
    relative (initial I) (outputs F) R N = batchCost (outputs F) N := by
  apply le_antisymm
  · obtain ⟨Z,hZ,hr⟩ := reserve_spec (outputs F) R N
    have hu := relative_le hZ ((((discard_run (Set.empty_subset (initial I))).smul N).left Z).trans hr)
    rw [Nat.mul_zero,zero_add] at hu
    exact hu.trans (reserve_upper _ _ _)
  obtain ⟨_,_,hr⟩ := relative_spec (initial I) (outputs F) R N
  obtain ⟨u,hc,hh⟩ := charge_run F hr
  have hu : Covers F N u := by
    intro T ht
    have he := hh T ht
    simp only [hits_add,hits_many,start_hits,hits_outputs ht,mul_one,mul_zero] at he
    omega
  rw [integer_exact]
  simp only [total_add,total_many,start_total,total_outputs,mul_zero] at hc
  have := hu.integer_upper
  omega

theorem reserve_original (F : Family n) (R N : ℕ) :
    reserveCost (outputs F) R N = batchCost (outputs F) N := by
  apply le_antisymm (reserve_upper _ _ _)
  obtain ⟨Z,hz,hr⟩ := reserve_spec (outputs F) R N
  obtain ⟨u,hu,hc⟩ := Cover.reserve_lower hr
  rw [integer_exact]
  exact (Nat.add_le_add_left hu.integer_upper _).trans hc

theorem shift (h : J ⊆ I) (F : Family n) :
    Shift (outputs F) (signed I J (outputs F)) I.card := by
  constructor
  · intro R N
    rw [reserve h,free_cost,reserve_original]
  · intro b p
    obtain ⟨q,hq,he⟩ := free_price I p F
    exact (transfer h _ _ _).mpr ⟨q,hq,he⟩
  intro b q
  have ht := (scheme h (outputs F)).supply.price (scheme h (outputs F)).recover q
  obtain ⟨p,_,he⟩ := ht
  exact ⟨p,he.trans (Nat.add_le_add_left (Nat.mul_le_mul_right b (initial_cost I)) _)⟩

theorem exact (h : J ⊆ I) (F : Family n) (R N : ℕ) :
    reserveCost (signed I J (outputs F)) R N = N*(F.card + I.card) + integerCost F N := by
  rw [(shift h F).reserve,reserve_original,integer_exact,Nat.mul_add]
  omega

end QGCT.Gap.Cover.Polarity
