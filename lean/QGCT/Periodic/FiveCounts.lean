module

public import QGCT.Periodic.Assembly

/-!
# The nonnegative multiplicities needed at length five
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


def pairs (x : ℕ) := (x^2 - x) / 2
def triples (x : ℕ) := (x^3 - x) / 3
def quads (x : ℕ) := (x^4 - x^2) / 4
def quints (x : ℕ) := (x^5 - x) / 5

private theorem residue {a b m : ℕ} (hm : 0 < m)
    (h : ∀ i : Fin m, i.val ^ a % m = i.val ^ b % m) (x : ℕ) :
    x ^ a % m = x ^ b % m := by
  have hm' : x % m ≡ x [MOD m] := Nat.mod_mod x m
  exact ((hm'.pow a).symm.trans ((show (x % m) ^ a ≡ (x % m) ^ b [MOD m] from
    h ⟨_,Nat.mod_lt _ hm⟩).trans (hm'.pow b)))

theorem counts (x : ℕ) :
    x + 2 * pairs x = x^2 ∧ x + 3 * triples x = x^3 ∧
    x^2 + 4 * quads x = x^4 ∧ x + 5 * quints x = x^5 := by
  have ha := residue (a := 2) (b := 1) (by decide : 0 < 2) (by decide) x
  have hb := residue (a := 3) (b := 1) (by decide : 0 < 3) (by decide) x
  have hc := residue (a := 4) (b := 2) (by decide : 0 < 4) (by decide) x
  have hd := residue (a := 5) (b := 1) (by decide : 0 < 5) (by decide) x
  rw [pow_one] at ha hb hd
  unfold pairs triples quads quints
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · decide
  have h₁ := Nat.pow_le_pow_right hx (by decide : 1 ≤ 2)
  have h₂ := Nat.pow_le_pow_right hx (by decide : 2 ≤ 3)
  have h₃ := Nat.pow_le_pow_right hx (by decide : 3 ≤ 4)
  have h₄ := Nat.pow_le_pow_right hx (by decide : 4 ≤ 5)
  rw [pow_one] at h₁
  omega

theorem supplies (x : ℕ) :
    pairs x ≤ triples x ∧ triples x ≤ quads x ∧ triples x ≤ quints x := by
  obtain ⟨ha,hb,hc,hd⟩ := counts x
  rcases x with _|_|x
  · decide
  · decide
  ring_nf at ha hb hc hd ⊢
  omega

end QGCT.Periodic
