module

public import QGCT.Gap.PromisePin

/-!
# Iterated XOR restriction with joint promised outputs

Carry the sign of the masked output through all pinning
steps and restore it only once. Every other promised
output which takes both values on the old rows is retained.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Promise

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Xor
open BooleanSemantics

variable {ρ : BitString n → BitString n} {c b : Bool}
  {p : Program signature (n+m) k} {U : Pool n}

def rows (ρ : BitString n → BitString n) : (m : ℕ) → BitString (n+m) → BitString (n+m)
  | 0 => ρ
  | m+1 => liftRows (rows ρ m)

theorem live_rows (hf : ¬Flat ρ f) (m : ℕ) : ¬Flat (rows ρ m) (maskParity f m) := by
  induction m with
  | zero => exact hf
  | succ m ih => exact live_mask ih

theorem live_skip (hf : ¬Flat ρ f) (m : ℕ) : ¬Flat (rows ρ m) (Xor.skip f m) := by
  induction m with
  | zero => exact hf
  | succ m ih => exact mt flat_tail.mp ih

theorem masked_signed (hf : ¬Flat ρ f) (hp : Has (rows ρ m) p (orient c (maskParity f m))) :
    ∃ d j, ∃ Q : Program signature n j,
      Has ρ Q (orient d f) ∧
      (∀ w, ¬Flat ρ w → Has (rows ρ m) p (Xor.skip w m) → Has ρ Q w) ∧
      j + 3*m + d.toNat ≤ k + c.toNat ∧
      Q.cost bcost + 3*m + d.toNat ≤ p.cost bcost + c.toNat ∧
      Q.cost notCost ≤ p.cost notCost := by
  induction m generalizing k c with
  | zero => exact ⟨c,k,p,hp,fun _ _ h => h,le_rfl,le_rfl,le_rfl⟩
  | succ m ih =>
    obtain ⟨a,i,t,ht,hv,hk,hb,hn⟩ := choose_pin (live_rows hf m) hp
    obtain ⟨d,j,Q,hQ,hu,hj,hb',hn'⟩ := ih ht
    exact ⟨d,j,Q,hQ,fun _ h w => hu _ h (hv _ (live_skip h _) w),by omega,by omega,hn'.trans hn⟩

theorem masked_recover (hf : ¬Flat ρ f) (hp : Has (rows ρ m) p (maskParity f m)) :
    ∃ j, ∃ Q : Program signature n j,
      Has ρ Q f ∧
      (∀ w, ¬Flat ρ w → Has (rows ρ m) p (Xor.skip w m) → Has ρ Q w) ∧
      j + 3*m ≤ k ∧ Q.cost bcost + 3*m ≤ p.cost bcost ∧
      Q.cost bcost + Q.cost notCost + 3*m ≤ p.cost bcost + p.cost notCost ∧
      Q.cost notCost ≤ p.cost notCost + 1 := by
  obtain ⟨d,j,Q,hQ,hu,hj,hb,hn⟩ := masked_signed hf (c:=false)
    (p:=p) (by rw [orient_zero]; exact hp)
  cases d with
  | false =>
    rw [orient_zero] at hQ
    exact ⟨j,Q,hQ,hu,by omega,by omega,by omega,by omega⟩
  | true =>
    simp at hj hb
    obtain ⟨v,hv,he⟩ := hQ
    obtain ⟨t,ht,ha,hw⟩ := Slices.Full.append Q .not (fun _ => v) (fun _ => hv)
    have ha' : Has ρ t f := by
      refine ⟨_,ha,?_⟩
      intro x
      change (!v (ρ x)) = f (ρ x)
      simp [he,orient]
    have h₁ : t.cost bcost = Q.cost bcost := hw _
    have h₂ : t.cost notCost = Q.cost notCost + 1 := hw _
    exact ⟨_,t,ha',fun u h w => (hu _ h w).mono ht,by omega,by omega,by omega,by omega⟩

theorem skip_eq {u : Wire n} (h : ∀ x, u (ρ x) = f (ρ x)) (m : ℕ) (x : BitString (n+m)) :
    Xor.skip u m (rows ρ m x) = Xor.skip f m (rows ρ m x) := by
  induction m with
  | zero => exact h x
  | succ m ih => simpa [Xor.skip,rows,liftRows,Xor.pin] using ih (Fin.tail x)

theorem mask_eq {u : Wire n} (h : ∀ x, u (ρ x) = f (ρ x)) (m : ℕ) (x : BitString (n+m)) :
    maskParity u m (rows ρ m x) = maskParity f m (rows ρ m x) := by
  induction m with
  | zero => exact h x
  | succ m ih => simp [maskParity_step,rows,liftRows,Xor.pin,ih]

theorem masked_construct (m : ℕ) {q : Program signature n k} (hq : Has ρ q f) :
    ∃ p : Program signature (n+m) (k+4*m), Has (rows ρ m) p (maskParity f m) ∧
      (∀ u, Has ρ q u → Has (rows ρ m) p (Xor.skip u m)) ∧
      p.cost bcost = q.cost bcost + 3*m ∧ p.cost notCost = q.cost notCost + m := by
  obtain ⟨u,hu,he⟩ := hq
  obtain ⟨p,hp,hv,hb,hn⟩ := Xor.construct m hu
  refine ⟨p,⟨_,hp,mask_eq he m⟩,?_,hb,hn⟩
  rintro _ ⟨w,hw,hd⟩
  exact ⟨_,hv _ hw,skip_eq hd m⟩

def Provides (ρ : BitString n → BitString n) (U : Pool n) (b : ℕ) :=
  ∃ k, ∃ p : Program signature n k, (∀ u ∈ U, Has ρ p u) ∧ p.cost bcost ≤ b

theorem masked_feasible (hf : ¬Flat ρ f) (hu : ∀ u ∈ U, ¬Flat ρ u) (m b : ℕ) :
    Provides (rows ρ m) (pending f U m) (b+3*m) ↔ Provides ρ (insert f U) b := by
  constructor
  · rintro ⟨k,p,hp,hb⟩
    obtain ⟨j,Q,hQ,hv,_,hc,_⟩ := masked_recover hf (hp _ (Set.mem_insert _ _))
    refine ⟨j,Q,?_,by omega⟩
    intro u h
    rcases Set.mem_insert_iff.mp h with rfl|h
    · exact hQ
    exact hv u (hu _ h) (hp _ (Or.inr ⟨u,h,rfl⟩))
  rintro ⟨k,q,hq,hb⟩
  obtain ⟨p,hp,hv,hc,_⟩ := masked_construct m (hq _ (Set.mem_insert _ _))
  refine ⟨_,p,?_,by omega⟩
  intro u h
  rcases Set.mem_insert_iff.mp h with rfl|⟨w,hw,rfl⟩
  · exact hp
  exact hv _ (hq _ (Or.inr hw))

end QGCT.Gap.PairTests.Isolation.Promise
