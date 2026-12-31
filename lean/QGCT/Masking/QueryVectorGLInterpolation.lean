module

public import QGCT.Masking.QueryVectorGLSpectrum

/-!
# Sharp spectral interpolation compatible with every coset section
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
namespace Fiber


open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic Matrix

variable {I L W : Type*} [Fintype W] [DecidableEq W]
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H

variable (t : CosetSection H)

local notation "V" => (Q → BitString n)


variable {F G : BitString n → BitString j} {c : ℕ}

open CyclicProjection

def slotAction (W : Type*) (π : Equiv.Perm I) : Equiv.Perm (I → W) where
  toFun x := x ∘ π
  invFun x := x ∘ π.symm
  left_inv x := by ext i;simp
  right_inv x := by ext i;simp

theorem unsigned_action :
    (probeFrob h s (fun _ : W => false)).val =
      basisMap ℂ (slotAction W (inputSlots Q (frob K p l))) := by
  rw [trivial_frob]
  ext y x
  simp only [twistedTensor_apply,Matrix.one_apply,prod_ite_zero,basisMap_apply]
  simp [slotAction,funext_iff]

theorem slot_avoider (hf : UniformLabels F c)
    (hm : 0<m) (hl : 2*m≤(2^j)^H.index) :
    ∃ B : GL V ℂ, ParallelToUnsigned h B ∧ Avoids (labels F) (labels F) B.val ∧
      EigenCap B.val (((2:ℝ)^j)^H.index/m-1) ∧ (1-B.val).rank ≤ m*c^H.index := by
  have hr : Fintype.card Q = H.index := by rw [Fintype.card_eq_nat_card,Subgroup.index_eq_card]
  have hw : Fintype.card (Q → BitString j) = (2^j)^H.index := by
    rw [Fintype.card_fun,rows,hr]
  obtain ⟨e,he⟩ := hf.chart
  let chart : V ≃ (Q → BitString j) × (Q → Fin c) := {
    toFun x := (F ∘ x,(Prod.snd ∘ e) ∘ x)
    invFun z i := e.symm (z.1 i,z.2 i)
    left_inv z := by funext i;simp [← he]
    right_inv z := by ext i <;> simp [← he] }
  let π := inputSlots Q (frob K p l)
  let σ := slotAction (BitString n) π
  let τ := slotAction (BitString j) π
  have hh (x y : V) : (chart (σ x)).2=(chart (σ y)).2 ↔ (chart x).2=(chart y).2 :=
    (slotAction (Fin c) π).injective.eq_iff (a:=(chart x).2) (b:=(chart y).2)
  rw [← hw] at hl
  obtain ⟨B,hs,ha,hp,hb⟩ := avoider (σ:=σ) (τ:=τ) (F:=labels F)
    chart (fun _ => rfl) (fun _ => rfl) hh hm hl
  rw [hw] at hp
  push_cast at hp
  rw [Fintype.card_fun,Fintype.card_fin,hr] at hb
  refine ⟨B,?_,ha,hp,hb⟩
  intro d
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,unsigned_action]
  exact hs.commutes

theorem uniform_spectral_minimum {U : GL V ℂ} (hu : UniformTransport h F G U)
    (hf : UniformLabels F c) (hm : 0<m) (hl : 2*m≤(2^j)^H.index) :
    IsLeast (avoidingRanks h F G U
      (fun B => EigenCap (U.inv*B.val) (((2:ℝ)^j)^H.index/m-1))) (m*c^H.index) := by
  have hr : Fintype.card Q = H.index := by rw [Fintype.card_eq_nat_card,Subgroup.index_eq_card]
  have hw : Fintype.card (Q → BitString j) = (2^j)^H.index := by
    rw [Fintype.card_fun,rows,hr]
  have hc : Fintype.card V = Fintype.card (Q → BitString j) * c^H.index := by
    rw [Fintype.card_fun,hf.card,hr,mul_pow,hw,rows]
  have lower (B : GL V ℂ) (hv : Avoids (labels F) (labels G) B.val)
      (hp : EigenCap (U.inv*B.val) (((2:ℝ)^j)^H.index/m-1)) :
      m*c^H.index ≤ (U.val-B.val).rank := by
    apply spectral_lower (label_support h hu) hv hc hm (hw.symm ▸ hl)
    rw [hw]
    push_cast
    exact hp
  refine ⟨?_,?_⟩
  · obtain ⟨B,hs,ha,hp,hb⟩ := slot_avoider h hf hm hl
    have hx : Avoids (labels F) (labels G) (U*B).val := (label_support h hu).multiply_avoids ha
    have hz : EigenCap (U.inv*(U*B).val) (((2:ℝ)^j)^H.index/m-1) := by
      rw [Units.val_mul,← mul_assoc,U.inv_val,one_mul]
      exact hp
    refine ⟨_,hx,?_,hz,le_antisymm ?_ (lower _ hx hz)⟩
    · intro d
      exact (show Commute U (probeFrob h d (fun _ => false : BooleanFunction n)) from
        hu d (fun _ => false) _).mul_left (hs d)
    rw [Units.val_mul,show U.val-U.val*B.val=U.val*(1-B.val) by rw [mul_sub,mul_one]]
    exact (Matrix.rank_mul_le_right ..).trans hb
  rintro _ ⟨B,ha,_,hp,rfl⟩
  exact lower B ha hp


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
