module

public import QGCT.Cycles.SatCloudBlocks

/-!
# Pointwise noisy suffix restrictions at almost full length

A common prefix list works on every raw suffix. Negatives have no
errors. A positive word may lose a different small fraction of the
list on each input. The same signs are used across the entire list.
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


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

def failures (f : Word → Bool) (c : Bool) (P : Fin q → ℕ → Word) (x : Word) :=
  univ.filter fun j => f (P j x.length ++ x) = c

structure AccurateList (f : Word → Bool) (n m t : ℕ) (c : Bool)
    (P : Fin q → ℕ → Word) : Prop where
  nonempty : 0 < q
  lengths : ∀ j s, s ≤ m → (P j s).length + s = n
  unified : Unified f n c
  sound : ∀ j (x : Word), x.length ≤ m → x ∉ sat.language → f (P j x.length ++ x) = c
  bound : ∀ x : Word, x.length ≤ m → x ∈ sat.language → t*(failures f c P x).card ≤ q

def Approx (f : Word → Bool) (n m t : ℕ) :=
  ∃ q : ℕ, ∃ c : Bool, ∃ P : Fin q → ℕ → Word, AccurateList f n m t c P

def rate (m b t : ℕ) := m*t / scale b + 1

theorem rate_pos (m b t : ℕ) : 0 < rate m b t := Nat.succ_pos _

theorem Law.failure_weight {c : Bool} {z : BitString r}
    (h : Law f n c (first r) z) (hr : q*r ≤ 2^b)
    {x : Word} (hn : x.length + border b r ≤ n) (hp : x ∈ sat.language) :
    scale b * (failures f c (trials (q := q) b n z) x).card ≤ x.length := by
  have hs : failures f c (trials (q := q) b n z) x ⊆ collisions b r q x := by
    intro j hj
    by_contra hw
    have he := (trials_fresh (n := n) z x hw).mpr hp
    have hl : (trials b n z j x.length ++ x).length = n := by
      rw [List.length_append,trials_length z j hr hn]
    have hv := (h _ hl (by
      unfold trials Suffix.insert
      rw [List.append_assoc]
      exact fun _ ha => force_first (block_inj ..) ha)).mp he
    exact hv (mem_filter.mp hj).2
  exact (Nat.mul_le_mul_left _ (card_le_card hs)).trans (collision_bound ..)

theorem Law.approximate {c : Bool} {z : BitString r}
    (h : Law f n c (first r) z) (hc : Unified f n c) (hq : 0 < q)
    (hr : q*r ≤ 2^b) (hn : m + border b r ≤ n) (ht : m*t ≤ q*scale b) :
    AccurateList f n m t c (trials (q := q) b n z) := by
  refine ⟨hq,fun j _ hs => trials_length z j hr (by omega),hc,?_,?_⟩
  · intro j x hx hp
    exact hc _ (by rw [List.length_append,trials_length z j hr (by omega)])
      (mt (trials_sound z j x) hp)
  intro x hx hp
  have he := (h.failure_weight hr (by omega : x.length + border b r ≤ n) hp).trans hx
  apply Nat.le_of_mul_le_mul_right _ (by unfold scale;positivity : 0 < scale b)
  rw [mul_assoc,mul_comm _ (scale b),mul_comm]
  exact (Nat.mul_le_mul_right _ he).trans ht

theorem Cap.approximate {M : ℕ} (h : Cap f n M)
    (hr : r+1 ≤ 2^b) (hs : M < 2^r)
    (hm : 8*b+19 ≤ m) (hn : m + border b r ≤ n)
    (hq : 0 < q) (hb : q*r ≤ 2^b) (ht : m*t ≤ q*scale b) :
    Approx f n m t := by
  have ha : (r+1)*(8*b+19)+24 ≤ n := by unfold border at hn;rw [add_mul,one_mul];omega
  have hc := (h.uniform_first hr ha hs).1
  obtain ⟨z,hz⟩ := h.law (by omega) hc (first r) (by simpa [BitString] using hs)
  exact ⟨q,_,_,hz.approximate hc hq hb hn ht⟩

theorem Cap.approximate_rate {M : ℕ} (h : Cap f n M)
    (hr : r+1 ≤ 2^b) (hs : M < 2^r)
    (hm : 8*b+19 ≤ m) (hn : m + border b r ≤ n)
    (hb : rate m b t*r ≤ 2^b) : Approx f n m t :=
  h.approximate hr hs hm hn (rate_pos ..) hb ((Nat.div_lt_iff_lt_mul
    (by unfold scale;positivity : 0 < scale b)).mp (Nat.lt_succ_self _)).le

theorem rate_bound {C s : ℕ} (hr : r ≤ C*m.size) (hs : C*(t+1) ≤ 2^s) :
    rate m (m.size+s) t*r < 2^(m.size+s) := by
  let u := scale (m.size+s)
  have ha : m.size ≤ u := by unfold u scale;omega
  have hb : rate m (m.size+s) t*m.size ≤ m*(t+1) := by
    unfold rate
    rw [add_mul,one_mul,mul_add,mul_one]
    exact Nat.add_le_add
      ((Nat.mul_le_mul_left (m*t/u) ha).trans (Nat.div_mul_le_self ..)) (Nat.size_le_self m)
  rw [pow_add]
  calc
    _ ≤ rate m (m.size+s) t*(C*m.size) := Nat.mul_le_mul_left _ hr
    _ = C*(rate m (m.size+s) t*m.size) := by ring
    _ ≤ C*(m*(t+1)) := Nat.mul_le_mul_left _ hb
    _ = m*(C*(t+1)) := by ring
    _ ≤ m*2^s := Nat.mul_le_mul_left _ hs
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.size_le.mp le_rfl) (by positivity)

theorem Cap.near_full {C s M : ℕ} (h : Cap f n M)
    (hr : M.size ≤ C*m.size) (hs : C*(t+1) ≤ 2^s)
    (hm : 8*(m.size+s)+19 ≤ m) (hn : m + border (m.size+s) M.size ≤ n) :
    Approx f n m t := by
  have hb := rate_bound hr hs
  have ha := (Nat.le_mul_of_pos_left _ (rate_pos ..)).trans_lt hb
  exact h.approximate_rate ha (Nat.size_le.mp le_rfl) hm hn hb.le

end Suffix

end CloudGeometry

end QGCT.Cycles
