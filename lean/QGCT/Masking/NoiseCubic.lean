module

public import QGCT.Masking.NoiseTag

/-!
# A thin set with many independent tags

The graph of the cubic over any binary extension field has at most
two points in common with each nonidentity translate. One extra bit
carries an arbitrary assignment on all field elements.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {m : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] (b : BinaryBasis m K)

include b in
theorem double_zero (u : K) : u + u = 0 := by
  have he := encode_shift b ((encode b).symm u) ((encode b).symm u)
  rw [shift_self,Equiv.apply_symm_apply] at he
  exact he.symm.trans (encode_zero b)

include b in
theorem cubic_pair {a u v : K} (ha : a ≠ 0)
    (h : (u+a)^3-u^3 = (v+a)^3-v^3) : u = v ∨ u = v+a := by
  have he : (3:K) * a * (u-v) * (u+v+a) = 0 := by
    linear_combination h
  have h₃ : (3:K) ≠ 0 := by
    rw [show (3:K) = 1+1+1 by norm_num,double_zero b,zero_add]
    exact one_ne_zero
  rcases mul_eq_zero.mp he with hh|hh
  · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero h₃ ha)))
  right
  have h₀ := double_zero b (v+a)
  linear_combination hh - h₀

def cube (u : BitString m) : BitString m := (encode b).symm ((encode b u)^3)

def graph : BooleanFunction (m+m) := fun x => decide (cube b (front m m x) = back m m x)

theorem graph_iff (x : BitString (m+m)) :
    graph b x = true ↔ (encode b (front m m x))^3 = encode b (back m m x) := by
  rw [graph,decide_eq_true_iff,cube,Equiv.symm_apply_eq]

theorem graph_inj {x y : BitString (m+m)} (hx : graph b x = true) (hy : graph b y = true)
    (he : encode b (front m m x) = encode b (front m m y)) : x = y := by
  have hb := (encode b).injective (((graph_iff b x).mp hx).symm.trans
      ((congrArg (· ^ 3) he).trans ((graph_iff b y).mp hy)))
  have hu := (encode b).injective he
  rw [← append_front_back x,hu,hb,append_front_back]

theorem graph_diff {x a : BitString (m+m)} (hx : graph b x = true)
    (hy : graph b (shift a x) = true) :
    (encode b (front m m x) + encode b (front m m a))^3 -
      (encode b (front m m x))^3 = encode b (back m m a) := by
  have he := (graph_iff b _).mp hy
  change (encode b (shift (front m m a) (front m m x)))^3 =
    encode b (shift (back m m a) (back m m x)) at he
  rw [encode_shift,encode_shift] at he
  rw [he,(graph_iff b _).mp hx,add_sub_cancel_left]

theorem graph_thin : Thin (graph b) := by
  intro a ha
  let D := univ.filter fun x => graph b x = true ∧ graph b (shift a x) = true
  change #D ≤ 2
  by_cases hd : D.Nonempty
  · obtain ⟨x,hx⟩ := hd
    obtain ⟨_,hx,hax⟩ := mem_filter.mp hx
    have h₀ : encode b (front m m a) ≠ 0 := by
      intro h0
      have he : encode b (front m m (shift a x)) = encode b (front m m x) := by
        change encode b (shift (front m m a) (front m m x)) = _
        rw [encode_shift,h0,add_zero]
      have hh := graph_inj b hax hx he
      have h := congrArg (shift x) hh
      rw [shift_comm a x,shift_twice,shift_self] at h
      exact ha h
    have hs : D ⊆ {x,shift a x} := by
      intro y hy
      obtain ⟨_,hy,hay⟩ := mem_filter.mp hy
      rcases cubic_pair b h₀ ((graph_diff b hy hay).trans (graph_diff b hx hax).symm) with h|h
      · exact mem_insert.mpr (Or.inl (graph_inj b hy hx h))
      apply mem_insert.mpr
      right
      apply mem_singleton.mpr
      apply graph_inj b hy hax
      exact h.trans (encode_shift b _ _).symm
    exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))
  simp [not_nonempty_iff_eq_empty.mp hd]

def marked (h : BooleanFunction m) : BooleanFunction (m+m+1) :=
  tag (graph b) (h ∘ front m m)

theorem marked_eval (h : BooleanFunction m) (x : BitString m) :
    marked b h (push false (Fin.append x (cube b x))) = h x := by
  simp [marked,tag,graph]

theorem marked_injective : Function.Injective (marked b) := by
  intro f g he
  funext x
  rw [← marked_eval b f x,he,marked_eval]

end Noise

end QGCT.Masking
