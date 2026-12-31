module

public import QGCT.Masking.QueryVectorDecoderBudget

/-!
# All nonzero binary output parities are simultaneously admissible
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

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable {x y δ : ℝ}
open Cycles (Policy)

variable {A W : ℕ → ℕ} {u a : ℝ}

variable {D : ℕ → ℕ}

def Component (π : BooleanFunction j) := LinearPhase π ∧ ∃ x, π x = true

variable {π : BooleanFunction j}

theorem Component.coord (i : Fin j) : Component (fun x => x i) :=
  ⟨fun _ _ => Bool.xor_comm _ _,fun _ => true,rfl⟩

theorem Component.zero (h : Component π) : π (origin j) = false := by
  have he := h.1 (origin j) (origin j)
  rwa [shift_origin,Bool.xor_self] at he

theorem Component.balanced (h : Component π) (hj : 0<j) : SpreadOut π (2^(j-1)) := by
  intro b
  obtain ⟨x,hx⟩ := h.2
  have hh : #{z | π z = b} ≤ #{z | π z ≠ b} := by
    apply card_le_card_of_injOn (Rigidity.translate x) _ (Rigidity.translate x).injective.injOn
    intro z hz
    rw [mem_coe,mem_filter,Rigidity.translate_apply,h.1 x z,hx,(mem_filter.mp hz).2]
    exact ⟨mem_univ _,by cases b <;> decide⟩
  have ht := card_filter_add_card_filter_not (s:=univ) (fun z => π z = b)
  rw [card_univ,show Fintype.card (BitString j)=2^(j-1)*2 by
    rw [← pow_succ,Nat.sub_add_cancel hj];simp [BitString]] at ht
  simp only [ne_eq] at hh
  omega

theorem Component.size (h : Component π) : Moments.size π ≤ 6*(j+1) := by
  have he : Noise.Low 2 π := by
    intro a b x
    simp only [diff,combine,translates,h.1 _ _]
    cases π a <;> cases π b <;> cases π x <;> decide
  have hh := he.size
  rw [pow_one] at hh
  omega

theorem Component.mem (h : Component π) (hj : 0<j) (hp : 2^(j-1)≤p) (hm : 6*(j+1)≤m) :
    π ∈ decoders j p m :=
  ⟨fun b => (h.balanced hj b).trans hp,(maximum_complexity _).trans
    (Nat.cast_le.mpr (h.size.trans hm))⟩

theorem Component.reference (h : Component π) {J : Encoder n j} (hn : j≤n)
    {r : ℕ} (hJ : Bundle r x ε y δ J) (hr : r≤n) :
    Moments.size (π ∘ J.base) ≤ 44*(n+1)^2 ∧ Tree r 1 (π ∘ J.base) := by
  refine ⟨(Interpolation.project_size J.base π).trans ?_,hJ.shared.parity hr _ h.1⟩
  apply (Nat.add_le_add (J.easy.trans hJ.cost) h.size).trans
  nlinarith only [hn,Nat.zero_le n]

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
