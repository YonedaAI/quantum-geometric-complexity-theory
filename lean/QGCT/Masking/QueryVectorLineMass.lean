module

public import QGCT.Masking.QueryVectorLineFamily

/-!
# From one variable slot to the full tensor multiplicity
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

def exchange (i : I) : Equiv.Perm (R × BitString n) :=
  Function.Involutive.toPerm (fun p => (line i p.1 p.2,p.1 i)) (by
    rintro ⟨u,x⟩
    simp [line])

variable [Fintype I]

theorem mass (i : I) (D : R → Prop) [DecidablePred D]
    (h : ∀ u, r < #{x | D (line i u x)}) :
    (2^n)^(Fintype.card I-1)*(r+1) ≤ #{z | D z} := by
  have hl : Fintype.card R * (r+1) ≤ ∑ u : R, ∑ x, if D (line i u x) then 1 else 0 := by
    simpa [← sum_filter] using
      (show ∑ _u : R, (r+1) ≤ ∑ u : R, #{x | D (line i u x)} from
        sum_le_sum (fun u _ => h u))
  have he := Equiv.sum_comp (exchange (n:=n) i) (fun p => if D p.1 then (1:ℕ) else 0)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  change (∑ u : R, ∑ x, if D (line i u x) then 1 else 0) = _ at he
  rw [he,Fintype.card_fun,rows] at hl
  have hp : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have hr : (∑ u : R, ∑ _x : BitString n, if D u then 1 else 0) =
      2^n * #{u | D u} := by
    rw [sum_comm]
    simp
  rw [hr,show (2^n)^Fintype.card I = 2^n*(2^n)^(Fintype.card I-1) by
    rw [← pow_succ',Nat.sub_add_cancel hp],mul_assoc] at hl
  exact Nat.le_of_mul_le_mul_left hl (by positivity)

theorem Separated.on_line (h : Separated E k r U V)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : Cheap k σ)
    (S T : Finset I) {i : I} (hi : i∈S) {u : R} {v : BitString n → R}
    {Y : Dictionary (n+k+2) k} (hm : Matched (line i u) v Y)
    (hd : #(varyingSites v) ≤ n+k) :
    r < #{x | phase (π ∘ E.write U) S (line i u x) ≠ phase (σ ∘ E.write V) T (v x)} := by
  obtain ⟨C,hC⟩ := hm.phase_read hd S T hi (π ∘ E.write U) (σ ∘ E.write V)
  apply (h.distinct hπ hσ C).trans_le
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,fun he => (mem_filter.mp hx).2 ((hC x).mp he)⟩

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
