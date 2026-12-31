module

public import QGCT.Masking.QueryVectorPositive

/-!
# A robust comparison gap that survives arbitrary repetition of the output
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

def burst (w : ℕ) (f : BooleanFunction n) : BitString n → BitString w := fun x _ => f x

def broadcast (k : ℕ) (v b u a : ℝ) : Magnitude.Tests :=
  fun _ f g => ∀ w, Views k v b u a (burst w f) (burst w g)

theorem Mode.scalar_le (π : Mode) (f : BooleanFunction n) : π.scalar f ≤ size f := by
  cases π with
  | gates => rw [congrFun Mode.gates_scalar n]
  | prices => exact Nat.ceil_le.mpr (maximum_complexity _)

theorem Mode.burst_le (π : Mode) (f : BooleanFunction n) (w : ℕ) :
    π.cost (coordinates (burst w f)) ≤ size f :=
  (π.mono (show coordinates (burst w f) ⊆ {f} by rintro _ ⟨i,rfl⟩;rfl)).trans (π.scalar_le f)

theorem Mode.burst_lower (π : Mode) (hw : w ≠ 0) (f : BooleanFunction n) :
    π.scalar f ≤ π.cost (coordinates (burst w f)) :=
  π.single ⟨⟨0,Nat.pos_of_ne_zero hw⟩,rfl⟩

theorem Mode.hard (π : Mode) {f : BooleanFunction n} (h : HardBall f d d d) :
    d < π.scalar f := by
  cases π with
  | gates =>
    rw [congrFun Mode.gates_scalar n]
    exact (hard_self h).1
  | prices =>
    exact Nat.lt_ceil.mpr (hard_self h).2

theorem Encoder.easy (J : Encoder n j) : poolCost (coordinates J.base) ≤ J.overhead := by
  unfold Encoder.overhead
  omega

theorem Bundle.gap {J : Encoder n j}
    (h : Bundle m (v^n) (1/b^n) (u^n) (1/a^n) J) (i : Fin j)
    (hm : m≤n) (hk : k≤3) (hr : radiusCost n d < 2^j) :
    Gap (broadcast k v b u a) n m 1 (38*(n+1)^2) d (2^j-1) := by
  let Q := J.wire i
  refine ⟨Set.range Q.write, Q.base, ⟨_,Q.write_zero⟩, ?_, h.shared.tree hm i, ?_, many_hard ?_ hr⟩
  · have hu := Mode.gates.single (show Q.base ∈ coordinates J.base from ⟨i,rfl⟩)
    rw [congrFun Mode.gates_scalar n] at hu
    exact hu.trans (J.easy.trans h.cost)
  · rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩ w
    exact ((h.pairwise (burst j f) (burst j g)).trim hk).map (fun z _ => z i)
  · rw [Set.ncard_range_of_injective Q.injective]
    simp [Nat.card_eq_fintype_card,BooleanFunction,BitString]

theorem persistent_gap (hα : 0<α) (hl : α<1) (hv : 0<v) (hb : 0<b) (hu : 0<u) (ha : 0<a)
    (hk : k≤3) (hr : v*b<2) (hs : u*a<(2:ℝ)^α) :
    Everywhere α 1 (broadcast k v b u a) := by
  obtain ⟨γ,hγ,hJ⟩ := universal hα hl hv hb hu ha hr hs
  obtain ⟨c,_,hc⟩ := wide hγ
  obtain ⟨p,hp,ht⟩ := radius_exponent c
  refine ⟨fun n => 38*(n+1)^2, by fun_prop,p,hp,?_⟩
  filter_upwards [hJ,hc,ht,width_lower hγ 1] with n hn hw hx hj
  obtain ⟨J,hj'⟩ := hn
  have hr' := hx (2^width γ n) ((Nat.pow_le_pow_right (by decide : 0<2) hw).trans
    (by rw [pow_mul];gcongr;omega))
  exact (hj'.gap ⟨0,hj⟩ (within hl.le n) hk (by omega)).mono (by omega)

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
