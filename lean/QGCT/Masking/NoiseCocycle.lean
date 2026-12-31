module

public import QGCT.Masking.NoiseDifferences

/-!
# A dimension-free correction bound for sparse higher differences

If every r-fold difference has support at most q, repair the first
differences individually. A cocycle discrepancy has support at most
3q and hence vanishes by the minimum weight bound. Integrate the
exact cocycle and absorb the remaining constant by averaging.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {n r q : ℕ} {f : BooleanFunction n}

theorem near_constant (h : ∀ v, weight (diff f v) ≤ q) :
    ∃ u, Low 1 u ∧ weight (combine f u) ≤ q := by
  obtain ⟨u,hu,v,b,hb,he⟩ := simultaneous f (emptyTable n)
  obtain ⟨p,hp⟩ := hu.readout
  have heq : u = fun _ => p (emptyTable n) := by funext x; exact (hp x).symm
  refine ⟨u,heq.symm ▸ Low.const 0 _,?_⟩
  have hh : b = false := by simpa [emptyTable,eq_comm] using hb (origin n)
  have hd : failures f v b = weight (diff f v) := by
    rw [diff,weight_combine]
    unfold failures edits
    congr 1
    ext x
    rw [mem_filter,mem_filter]
    simp [translates,hh,ne_comm]
  rw [weight_combine]
  exact he.trans (hd.trans_le (h v))

def Cocycle (p : BitString n → BooleanFunction n) :=
  ∀ u v, p (shift u v) = combine (p u) (translates (p v) u)

def integrate (p : BitString n → BooleanFunction n) (x : BitString n) := p x (origin n)

theorem Cocycle.integrates {p : BitString n → BooleanFunction n} (h : Cocycle p)
    (v : BitString n) : diff (integrate p) v = p v := by
  funext x
  rw [diff,combine,translates,integrate,integrate,shift_comm v,h]
  simp [combine,translates]

theorem repair_cocycle {p : BitString n → BooleanFunction n}
    (hp : ∀ v, Low r (p v)) (he : ∀ v, weight (combine (diff f v) (p v)) ≤ q)
    (hq : 0 < r → 2^(r-1) * (3*q) < 2^n) : Cocycle p := by
  intro u v
  let a := fun w => combine (diff f w) (p w)
  let D := combine (p (shift u v)) (combine (p u) (translates (p v) u))
  have hl : Low r D := (hp _).add ((hp u).add ((hp v).translate u))
  have hid : D = combine (a (shift u v)) (combine (a u) (translates (a v) u)) := by
    unfold D a
    rw [diff_cocycle]
    have hx (A B C D E : Bool) : (A ^^ (B ^^ C)) =
        (((D ^^ E) ^^ A) ^^ ((D ^^ B) ^^ (E ^^ C))) := by decide +revert
    funext x
    exact hx _ _ _ _ _
  have hw : weight D ≤ 3*q := by
    rw [hid]
    have ht : weight (translates (a v) u) ≤ q := (weight_translate _ _).trans_le (he v)
    apply (weight_add _ _).trans
    apply le_trans (Nat.add_le_add (he _) ((weight_add _ _).trans (Nat.add_le_add (he u) ht)))
    omega
  have hz : ∀ x, D x = false := by
    cases r with
    | zero => exact hl
    | succ r => exact hl.zero_of_light ((Nat.mul_le_mul_left _ hw).trans_lt
        (by simpa using hq (Nat.succ_pos _)))
  have hx (x y : Bool) : (x ^^ y) = false → x = y := by decide +revert
  exact funext fun x => hx _ _ (hz x)

theorem Rare.correct (h : Rare q r f) (hq : 2 ≤ r → 2^(r-2) * (3*q) < 2^n) :
    ∃ u, Low r u ∧ weight (combine f u) ≤ q := by
  induction r generalizing f with
  | zero =>
    refine ⟨emptyTable n,fun _ => rfl,?_⟩
    have he : combine f (emptyTable n) = f := by funext; simp [combine,emptyTable]
    rw [he]
    exact h
  | succ r ih =>
    have hq' : 2 ≤ r → 2^(r-2) * (3*q) < 2^n := by
      intro hr
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show r-2 ≤ r+1-2 by omega))).trans_lt (hq (by omega))
    choose p hp he using fun v => ih (h v) hq'
    have hc := repair_cocycle hp he (fun hr => by
      simpa only [show r+1-2 = r-1 by omega] using hq (by omega))
    have hu : Low (r+1) (integrate p) := by
      intro v
      rw [hc.integrates]
      exact hp v
    have hh (v) : weight (diff (combine f (integrate p)) v) ≤ q := by
      rw [diff_combine,hc.integrates]
      exact he v
    obtain ⟨w,hw,hd⟩ := near_constant hh
    have hw' : Low (r+1) w := by
      have he : w = fun _ => w (origin n) := funext hw.constant
      rw [he]
      exact Low.const _ _
    refine ⟨combine (integrate p) w,hu.add hw',?_⟩
    have heq : combine f (combine (integrate p) w) = combine (combine f (integrate p)) w :=
      by funext; simp [combine]
    rwa [heq]

end Noise

end QGCT.Masking
