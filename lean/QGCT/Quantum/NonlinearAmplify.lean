module

public import QGCT.Quantum.NonlinearProject

/-!
# Arbitrary finite local legends with a linear site budget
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

lemma large_bits (ν : V → W) (r ℓ : ℕ) (hL : 0 < L) (hv : Fintype.card V ≤ L*n) :
    200*Venue.palette 6 r*(ℓ*(large ν (ℓ*L) r).card) ≤ n := by
  let B := large ν (ℓ*L) r
  have h : hubs (ℓ*L) r*B.card ≤ ∑ w, mult ν w := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact (sum_le_sum (fun _ e => (mem_filter.mp e).2.le)).trans
      (sum_le_sum_of_subset (subset_univ _))
  rw [mult_sum,hubs] at h
  apply Nat.le_of_mul_le_mul_left _ hL
  rw [show L*(200*Venue.palette 6 r*(ℓ*B.card)) =
    200*(ℓ*L)*Venue.palette 6 r*B.card from by ring]
  exact h.trans hv

private lemma amplify_aux {v p h e c g q n : ℕ}
    (hc : n ≤ 60*c) (hh : 200*p*h ≤ n) (he : 200*p*e ≤ n)
    (hu : q*(c*v) ≤ p*(q*((h+e)*v)) + g) : q*(n*v) ≤ 150*g := by
  linarith only [hu,Nat.mul_le_mul_left (q*v) hc,
    Nat.mul_le_mul_left (q*v) hh,Nat.mul_le_mul_left (q*v) he]

theorem amplify (p : Crosses G X Y data)
    (hc : Clustered G ν) (ha : Away G X Y S b) (hX : Function.Injective X)
    (hS : n ≤ 44*S.card) (hL : 0 < L) (hv : Fintype.card V ≤ L*n)
    (hq : 0 < q) (hb : reach q (ℓ*L) ≤ b)
    (hd : Describes data θ (fun x v => f x (ν v))) (he : Fintype.card Advice ≤ 2^h)
    (hz : Fintype.card Z ≤ 2^ℓ) (hl : 0 < ℓ) (hh : tax q (ℓ*L)*h ≤ n) :
    q*(n*volume I) ≤ 150*∑ w, influence f w := by
  have hv' : Fintype.card V ≤ ℓ*L*n :=
    hv.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hl))
  obtain ⟨r,hr,T,hT,_,_,hp⟩ :=
    Classical.choose_spec (schedule_bound q (ℓ*L) q 0) (copiesAt ν) hv'
  obtain ⟨S',hs,hc',hp'⟩ := hp.reserve hT hq G hX hS
  have hb' : r ≤ b := le_trans hr hb
  have ha' : Away G X Y S' r := fun _ hi h => ha _ (hs hi) (G.mono _ hb' h)
  have hu := projected p hc ha' hX hp' (fun _ ht => hp.early ht) hd he hz
  rw [hT] at hu
  have ht : 200*Venue.palette 6 r ≤ tax q (ℓ*L) := by simpa [hubs,tax,reach] using hubs_mono 1 hr
  exact amplify_aux hc' ((Nat.mul_le_mul_right h ht).trans hh) (large_bits ν r ℓ hL hv) hu


end QGCT.Quantum.Nonlinear
