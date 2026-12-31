module

public import QGCT.Masking.QueryVectorGlobalSites

/-!
# Truth-table edits on varying and fixed slots along a tensor line
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}
open QGCT.Langlands.Arithmetic

namespace Fiber

variable {I : Type*} {N : ℕ}

local notation "R" => (I → BitString n)

variable {r : ℕ} {E : Encoder n j} {U V : Payload j} {π σ : BooleanFunction j}
set_option synthInstance.maxSize 2048

variable [Fintype I]

/-- Only target sites varying along the chosen line need meet the
unedited target table. All fixed sites can receive arbitrary changes. -/
theorem Separated.noisy_line (h : Separated E k r U V)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : Cheap k σ)
    (S T L : Finset I) {i : I} (hi : i∈S) {u : R} {v : BitString n → R}
    {Y : Dictionary (n+k+2) k} (hm : Matched (line i u) v Y)
    (hl : T ∩ varyingSites v ⊆ L) (hd : #L ≤ n+k) (f g : BooleanFunction n) :
    r < #{x | phase f S (line i u x) ≠ phase g T (v x) ∨
      (π ∘ E.write U) x ≠ f x ∨ ∃ j∈L, (σ ∘ E.write V) (v x j) ≠ g (v x j)} := by
  obtain ⟨D,b,hb⟩ := hm.read
  obtain ⟨a,P,ha⟩ := phase_pack Y b i ((card_le_card hl).trans hd)
  obtain ⟨c,hc⟩ := phase_const f (S.erase i) u
  obtain ⟨e,he⟩ := phase_vary g T v
  let C : Record n (n+k+2) k (n+k) := (Y,D,a,P,e ^^ c)
  apply (h.distinct hπ hσ C).trans_le
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra! ht
  apply (mem_filter.mp hx).2
  have hp : phase g (T ∩ varyingSites v) (v x) =
      phase (σ ∘ E.write V) (T ∩ varyingSites v) (v x) := by
    unfold phase QGCT.Langlands.Arithmetic.walsh
    exact prod_congr rfl fun j hj => congrArg phaseSign (ht.2.2 j (hl hj)).symm
  have hh := ht.1
  rw [phase_line f hi,hc,he,hp,← hb,ha] at hh
  change _ = phase (σ ∘ E.write V) P (panel Y a (select Y D x)) * phaseSign (e ^^ c)
  rw [ht.2.1,phaseSign_xor,← mul_assoc,← hh,mul_assoc,← pow_two,phaseSign_sq,mul_one]

theorem slot_mass (i : I) (D : BitString n → Prop) [DecidablePred D] :
    #{u : R | D (u i)} = (2^n)^(Fintype.card I-1)*#{x | D x} := by
  have he := Equiv.sum_comp (exchange (n:=n) i) (fun p => if D p.2 then (1:ℕ) else 0)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  change (∑ u : R, ∑ _x : BitString n, if D (u i) then 1 else 0) = _ at he
  rw [sum_comm] at he
  have hp : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have hh : 2^n * #{u : R | D (u i)} = (2^n)^Fintype.card I * #{x | D x} := by
    simpa using he
  rw [show (2^n)^Fintype.card I = 2^n*(2^n)^(Fintype.card I-1) by
    rw [← pow_succ',Nat.sub_add_cancel hp],mul_assoc] at hh
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hh

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
