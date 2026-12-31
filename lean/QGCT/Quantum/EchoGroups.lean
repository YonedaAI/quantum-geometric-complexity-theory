module

public import QGCT.Quantum.EchoReserve

/-!
# Global records for large fibers, disjoint local records for the rest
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

def mult (ν : V → W) (w : W) := (univ.filter fun v => ν v = w).card

def copiesAt (ν : V → W) (v : V) := mult ν (ν v)

def Clustered (G : Venue V 6) (ν : V → W) :=
  ∀ v w, ν v = ν w → w ∈ G.ball v (copiesAt ν v)

def large (ν : V → W) (L r : ℕ) :=
  univ.filter fun w => hubs L r < mult ν w

def front (G : Venue V 6) (X : I → V) (ν : V → W)
    (L r : ℕ) (S : Finset I) (t : ℕ) :=
  ((surface G X S t).image ν) \ large ν L r

lemma mult_sum (ν : V → W) : ∑ w, mult ν w = Fintype.card V := by
  simpa [mult] using sum_fiberwise univ ν (fun _ => (1:ℕ))

lemma large_bound (ν : V → W) (r : ℕ) (hL : 0 < L) (hv : Fintype.card V ≤ L*n) :
    200*Venue.palette 6 r*(large ν L r).card ≤ n := by
  have h : hubs L r*(large ν L r).card ≤ ∑ w, mult ν w := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact (sum_le_sum (fun _ e => (mem_filter.mp e).2.le)).trans
      (sum_le_sum_of_subset (subset_univ _))
  rw [mult_sum,hubs] at h
  apply Nat.le_of_mul_le_mul_left _ hL
  rw [show L*(200*Venue.palette 6 r*(large ν L r).card) =
    200*L*Venue.palette 6 r*(large ν L r).card from by ring]
  exact h.trans hv

lemma fronts (hc : Clustered G ν) (hb : Apart G X S r)
    (hp : Clear G X (copiesAt ν) L r T S) (hs : s ∈ T) (ht : t ∈ T)
    (he : s < t) (hrt : t < r) :
    Disjoint (front G X ν L r S s) (front G X ν L r S t) := by
  apply disjoint_left.mpr
  intro w h₁ h₂
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_sdiff.mp h₁).1
  obtain ⟨u,hu,heq⟩ := mem_image.mp (mem_sdiff.mp h₂).1
  obtain ⟨i,hi,hv'⟩ := mem_biUnion.mp hv
  obtain ⟨j,hj,hu'⟩ := mem_biUnion.mp hu
  have ha : copiesAt ν v ≤ hubs L r := le_of_not_gt fun e =>
    (mem_sdiff.mp h₁).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  have hd := (hp s hs i hi v hv' ha).2 t ht he
  have hx := G.mono _ hd (G.extend (mem_sdiff.mp hv').1 (hc _ _ heq.symm))
  by_cases hij : i = j
  · subst j
    exact (mem_sdiff.mp hu').2 hx
  exact disjoint_left.mp (hb _ hi _ hj hij) (G.mono _ hrt.le hx) (G.inside hrt _ hu')

end QGCT.Quantum.Echo
