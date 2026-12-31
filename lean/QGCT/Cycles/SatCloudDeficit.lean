module

public import QGCT.Cycles.SatCloudSensitivity

/-!
# Superpolynomial same-color families from a growing deficit

Subtract the order budget from eight ninths of the raw length, or the
positive sensitivity budget from the raw length. If either gap beats
all multiples of the binary length times its binary length on
arbitrarily large slices, every polynomial cloud target is exceeded.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


open Filter

def slack (n : ℕ) := n.size * (n.size.size+1)

def costConstant (a d : ℕ) := 8*((a+d+1)*(8*(a+d+1)+27)+229)

theorem slack_pos (hn : 1 ≤ n) : 1 ≤ slack n := by
  have hs : 1 ≤ n.size := Nat.lt_size.mpr (by simpa)
  exact Nat.mul_pos hs (Nat.succ_pos _)

theorem slack_budget (a d : ℕ) (hn : 1 ≤ n) :
    8*(pinCost (a+n.size*d+1) + 229) ≤ costConstant a d * slack n := by
  let M := a+d+1
  let r := a+n.size*d+1
  have hs : 1 ≤ n.size := Nat.lt_size.mpr (by simpa)
  have hr : r ≤ M*n.size := by
    unfold M r
    nlinarith
  have hr' : r.size ≤ M+n.size.size := by
    rw [Nat.size_le,pow_add]
    exact hr.trans_lt ((Nat.mul_le_mul_left _ (Nat.size_le.mp le_rfl
      : n.size < 2^n.size.size).le).trans_lt
      (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)))
  have hm : 8*r.size+19 ≤ (8*M+27)*(n.size.size+1) := by nlinarith
  have hp : pinCost r ≤ M*(8*M+27)*slack n := by
    exact (Nat.mul_le_mul hr hm).trans_eq (by unfold slack;ring)
  have hz := Nat.mul_le_mul_left 229 (slack_pos hn)
  change 8*(pinCost r+229) ≤ 8*(M*(8*M+27)+229)*slack n
  nlinarith only [hp,hz]

def Gap (A : Type*) [Ring A] (f : Word → Bool) (n c : ℕ) :=
  (∃ k, Supported A n k f ∧ 9*k + c*slack n < 8*n) ∨
  (∃ k, Bounded n k f ∧ k + c*slack n < n)

theorem Gap.cloud {A : Type*} [Ring A] {a : ℕ}
    (h : Gap A f n (costConstant a d)) (hn : 1 ≤ n) :
    ∃ r > a*(n+1)^d, Nonempty (Cloud f n r) := by
  let s := a+n.size*d+1
  have hs : 1 ≤ s := Nat.succ_pos _
  have hb := slack_budget a d hn
  refine ⟨2^(s-1),by simpa [s] using raw_power a d n,?_⟩
  rcases h with ⟨k,hk,he⟩|⟨k,hk,he⟩
  · exact hk.eight_cloud hs (by unfold s;omega)
  obtain ⟨M⟩ := hk.neighbors hs (by unfold s;omega)
  exact ⟨M.cloud (by positivity)⟩

theorem large_deficit {A : Type*} [Ring A]
    (h : ∀ c, ∃ᶠ n : ℕ in atTop, Gap A f n c) (a d N : ℕ) :
    ∃ n ≥ N, ∃ r > a*(n+1)^d, Nonempty (Cloud f n r) := by
  obtain ⟨n,hs,hn,hm⟩ := ((h (costConstant a d)).and_eventually
    ((eventually_ge_atTop N).and (eventually_ge_atTop 1))).exists
  exact ⟨n,hn,hs.cloud hm⟩

theorem deficit_obstruction {A : Type*} [Ring A]
    (h : ∀ c, ∃ᶠ n : ℕ in atTop, Gap A f n c) (d : ℕ) : ¬ Assisted f d := by
  intro ha
  obtain ⟨_,_,_,hr,⟨C⟩⟩ := large_deficit h 36 (d*2) 0
  exact hr.not_ge (C.bound ha)


theorem hard_rows {b t : ℕ} (A : Type*) [Ring A]
    (ha : Assisted f d) (hb : 1 ≤ b) (hr : r ≤ 2^b)
    (hn : 1 ≤ extent b r p q t) (hh : 2*(36*(extent b r p q t+1)^(d*2)) < 2^r) :
    ∃ c : Bool, (∀ y : Word, y.length = extent b r p q t → y ∉ sat.language → f y = c) ∧
      ∃ S : Finset (BitString r), S.card ≤ 36*(extent b r p q t+1)^(d*2) ∧
      ∀ u ∉ S, f (needle b p q t u) = (!c) ∧
        9*t-1 ≤ (sensitive f (needle b p q t u)).card ∧
        ∀ k, Support A k f (needle b p q t u) → 8*t ≤ k := by
  obtain ⟨c,hc,hs⟩ := (needle_separated hb hr).concentration ha hn
    (by simpa [BitString,Fintype.card_fun] using hh)
  refine ⟨c,hc,_,hs,fun u hu => ?_⟩
  have he : f (needle b p q t u) ≠ c := fun h => hu (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨Bool.eq_not_of_ne he,candidate_sensitive b p q t u (fun j hj h => ?_),
    fun k hk => le_of_not_gt (fun hl => ?_)⟩
  · exact he (h.symm.trans (hc _ (by rw [toggle_length,needle_length _ hr])
      (needle_toggle _ _ _ _ _ _ hj)))
  obtain ⟨F,hF⟩ := needle_isolated b p q t u hl
  obtain ⟨y,hy,hd,hf⟩ := hk.dark hF
  exact he (hf.symm.trans (hc y (hy.trans (needle_length u hr)) hd))

end CloudGeometry

end QGCT.Cycles
