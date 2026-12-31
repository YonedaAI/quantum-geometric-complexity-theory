module

public import QGCT.Quantum.EchoDisjoint

/-!
# An unbounded sensitivity factor for groups of arbitrarily many sites
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

variable {V W I : Type} {r s t H D n q L b k : ℕ}
    {T : Finset ℕ}

open scoped Classical

variable [Fintype V] {G : Venue V 6} {a : V → ℕ} {X Y : I → V}
    {S : Finset I}

variable [Fintype W] [DecidableEq W] {ν : V → W}

variable [Fintype I] {Advice Symbol : Type} [Fintype Advice] [Fintype Symbol]
    {θ : (I → Bool) → Advice} {f : (I → Bool) → W → Symbol}
    {data : (I → Bool) → W → Bool} {h : ℕ}

/-- Uniform separation radius needed for q projected recovery shells
in a system with at most L sites per data unit. -/
def reach (q L : ℕ) := Classical.choose (schedule_bound q L q 0)

def tax (q L : ℕ) := 200*Venue.palette 6 (reach q L)

private lemma amplify_aux {v p h e c g q n : ℕ}
    (hc : n ≤ 60*c) (hh : 200*p*h ≤ n) (he : 200*p*e ≤ n)
    (hu : q*(c*v) ≤ p*(q*((h+e)*v)) + g) : q*(n*v) ≤ 150*g := by
  linarith only [hu,Nat.mul_le_mul_left (q*v) hc,
    Nat.mul_le_mul_left (q*v) hh,Nat.mul_le_mul_left (q*v) he]

/-- No degree bound is imposed on the groups of repeated sites.
Only the total number of occurrences is bounded. -/
theorem Crosses.amplify (p : Crosses G X Y (fun x v => data x (ν v)))
    (hc : Clustered G ν) (ha : Away G X Y S b) (hX : Function.Injective X)
    (hS : n ≤ 44*S.card) (hL : 0 < L) (hv : Fintype.card V ≤ L*n)
    (hq : 0 < q) (hb : reach q L ≤ b)
    (hd : Describes data θ f) (he : Fintype.card Advice ≤ 2^h) (hh : tax q L*h ≤ n) :
    q*(n*volume I) ≤ 150*∑ w, influence f w := by
  obtain ⟨r,hr,T,hT,_,_,hp⟩ :=
    Classical.choose_spec (schedule_bound q L q 0) (copiesAt ν) hv
  obtain ⟨S',hs,hc',hp'⟩ := hp.reserve hT hq G hX hS
  have hb' : r ≤ b := le_trans hr hb
  have ha' : Away G X Y S' r := fun _ hi h => ha _ (hs hi) (G.mono _ hb' h)
  have hu := p.projected hc ha' hX hp' (fun _ ht => hp.early ht) hd he
  rw [hT] at hu
  have ht : 200*Venue.palette 6 r ≤ tax q L := by simpa [hubs,tax,reach] using hubs_mono 1 hr
  exact amplify_aux hc' ((Nat.mul_le_mul_right h ht).trans hh) (large_bound ν r hL hv) hu

end QGCT.Quantum.Echo
