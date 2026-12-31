module

public import QGCT.Generation.Theorem

/-!
# Representing a cycle of a unitary matrix as a regular action
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Matrix Finset

namespace QGCT.Generation

open QGCT.Marked QGCT.Invariants

variable {n : ℕ} [NeZero n] {W : Type*} [Fintype W] [DecidableEq W]
  {U : Matrix W W ℂ} {v : W → ℂ}

def residue (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := i.val
  invFun z := ⟨z.val,z.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv _ := ZMod.natCast_zmod_val _

def turns (U : Matrix W W ℂ) (i : ZMod n) := U ^ i.val

omit [NeZero n] in
theorem rotate (h : U ^ n = 1) (a : ℕ) : U ^ (a % n) = U ^ a := by
  calc
    _ = U ^ (a % n + n * (a / n)) := by rw [pow_add,pow_mul,h,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem regular_cycle (hc : Fintype.card W = n) (hu : Uᴴ * U = 1)
    (hv : Cyclic U v n) : Regular (turns (n := n) U) v := by
  have h0 : turns U (0 : ZMod n) = 1 := by rw [turns,ZMod.val_zero,pow_zero]
  have ha (i j : ZMod n) : turns U (i+j) = turns U i * turns U j := by
    rw [turns,ZMod.val_add,rotate hv.1,pow_add]
    rfl
  refine ⟨h0,ha,?_,hc.trans (ZMod.card n).symm,?_⟩
  · intro i
    exact left_inv_eq_right_inv (isometry hu i.val)
      (show turns U i * turns U (-i) = 1 by rw [← ha,add_neg_cancel,h0])
  have he : columns (turns (n := n) U) v =
      reindex (Equiv.refl W) (residue n) (orbit U v n) := rfl
  rw [he,rank_reindex,hv.2,hc]

def forward (n : ℕ) [NeZero n] : Travel (ZMod n) Unit where
  move _ := 1
  cost _ := 1
  dist i := i.val
  zero := ZMod.val_zero
  triangle i j := by
    apply (ZMod.val_add_le _ _).trans
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.add_le_add_right (Nat.mod_le _ _) _
  path i := by
    refine ⟨List.replicate i.val (),?_,?_⟩
    · simp [List.map_replicate,nsmul_eq_mul]
    simp [spend,List.map_replicate]

theorem forward_pair (hn : 2 ≤ n) :
    ∃ i j : ZMod n, i ≠ j ∧ i.val + j.val = 2*n - 3 ∧
      ∀ a b : ZMod n, a ≠ b → a.val + b.val ≤ i.val + j.val := by
  refine ⟨↑(n-1),↑(n-2),?_⟩
  have hh := ZMod.val_natCast_of_lt (show n-1 < n by omega)
  have hg := ZMod.val_natCast_of_lt (show n-2 < n by omega)
  rw [hh,hg]
  refine ⟨fun h => ?_,by omega,fun a b hab => ?_⟩
  · rw [h,hg] at hh
    omega
  have := (ZMod.val_injective n).ne hab
  have := a.val_lt
  have := b.val_lt
  omega

theorem forward_price (hn : 2 ≤ n) (hc : Fintype.card W = n) (hu : Uᴴ * U = 1)
    (hv : Cyclic U v n) :
    IsLeast {d | spans (turns U) v (forward n) 1 d} (2*n-2) := by
  obtain ⟨i,j,hij,he,hm⟩ := forward_pair hn
  have h := (regular_cycle hc hu hv).price (forward n) 1 i j hij hm
  rwa [show (forward n).dist i + 1 + (forward n).dist j = 2*n-2 from
    (show i.val + 1 + j.val = 2*n-2 by omega)] at h

end QGCT.Generation
