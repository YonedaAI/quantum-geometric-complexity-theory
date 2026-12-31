module

public import QGCT.Quantum.NonlinearReconstruct

/-!
# An entropy budget for any common record, independent of its alphabet size
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo

variable {V W I : Type} {r s t H D n q L b k : ℕ}
    {T : Finset ℕ}

open scoped Classical

variable [Fintype V] {G : Venue V 6} {a : V → ℕ} {X Y : I → V}
    {S : Finset I}

variable [Fintype W] [DecidableEq W] {ν : V → W}

variable [Fintype I] {Advice Z : Type} [Fintype Advice] [Fintype Z]
    {θ : (I → Bool) → Advice} {f : (I → Bool) → W → Z}
    {data : (I → Bool) → V → Bool} {h ℓ : ℕ}

theorem priced_amplify (p : Crosses G X Y data)
    (hc : Clustered G ν) (ha : Away G X Y S b) (hX : Function.Injective X)
    (hS : n ≤ 44*S.card) (hL : 0 < L) (hv : Fintype.card V ≤ L*n)
    (hq : 0 < q) (hb : reach q (ℓ*L) ≤ b)
    (hd : Describes data θ (fun x v => f x (ν v))) (he : Price θ h)
    (hz : Fintype.card Z ≤ 2^ℓ) (hl : 0 < ℓ) (hh : tax q (ℓ*L)*h ≤ n) :
    q*(n*volume I) ≤ 150*∑ w, influence f w := by
  have hv' : Fintype.card V ≤ ℓ*L*n :=
    hv.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hl))
  obtain ⟨r,hr,T,hT,_,_,hp⟩ :=
    Classical.choose_spec (schedule_bound q (ℓ*L) q 0) (copiesAt ν) hv'
  obtain ⟨S',hs,hc',hp'⟩ := hp.reserve hT hq G hX hS
  have hb' : r ≤ b := le_trans hr hb
  have ha' : Away G X Y S' r := fun _ hi h => ha _ (hs hi) (G.mono _ hb' h)
  have hu := priced_projected p hc ha' hX hp' (fun _ ht => hp.early ht) hd he hz
  rw [hT] at hu
  have ht : 200*Venue.palette 6 r ≤ tax q (ℓ*L) := by simpa [hubs,tax,reach] using hubs_mono 1 hr
  have hh' := (Nat.mul_le_mul_right h ht).trans hh
  have he' := large_bits ν r ℓ hL hv
  linarith only [hu,Nat.mul_le_mul_left (q*volume I) hc',
    Nat.mul_le_mul_left (q*volume I) hh',Nat.mul_le_mul_left (q*volume I) he']


end QGCT.Quantum.Nonlinear
