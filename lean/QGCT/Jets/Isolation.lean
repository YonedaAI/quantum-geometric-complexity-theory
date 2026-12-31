module

public import QGCT.Jets.Ladder

/-!
# Peeling off one high frequency in every representation

Near t+1, a sum of d+1 rungs, unless exactly t+1, must be
t plus a single high rung. This rung occurs once in every
representation. There is no assumption of additive independence.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

variable {g : ℕ → ℝ} {d k : ℕ} {t : ℝ}

theorem Approach.fresh (h : Approach g) (ht : Isolated g d t) :
    ∀ᶠ j in atTop, ∀ l : List ℕ, l.length = d → total g l = t → j ∉ l := by
  have hs : Tendsto (fun j => t + g (j+1) - g j) atTop (𝓝 t) := by
    have hp := h.limit.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def,add_sub_cancel_right] using
      (hp.const_add t).sub h.limit
  filter_upwards [hs.eventually ht] with j hj l hl he hm
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hm
  have heq : t + g (j+1) - g j = t := by
    apply hj
    refine ⟨a ++ (j+1)::b,by simpa using hl,?_⟩
    simp only [total_append,total_cons] at he ⊢
    linarith
  exact (Nat.succ_ne_self j) (h.inj (show g (j+1) = g j by linarith))

theorem Approach.peel (h : Approach g) (ht : Isolated g d t) :
    ∀ᶠ s in 𝓝 (t+1), s ≠ t+1 → ∀ l : List ℕ, l.length = d+1 → total g l = s →
      ∃ j, s = t + g j ∧ l.count j = 1 := by
  have lim : Tendsto (fun z : ℝ × ℕ => z.1 - g z.2) (𝓝 (t+1) ×ˢ atTop) (𝓝 t) := by
    simpa only [add_sub_cancel_right,Function.comp_def] using
      (tendsto_fst (f := 𝓝 (t+1)) (g := (atTop : Filter ℕ))).sub (h.limit.comp tendsto_snd)
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp (lim.eventually ht)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hQ.and (h.fresh ht))
  let S := {s | ∃ l : List ℕ, l.length = d+1 ∧ total g l = s ∧ ∀ i ∈ l, i < N}
  have hS : (S \ {t+1}).Finite := (limited g N (d+1)).sdiff
  filter_upwards [hP,hS.isClosed.isOpen_compl.eventually_mem
    (show t+1 ∈ (S \ {t+1})ᶜ by simp)] with s hs hs' hn l hl he
  have hbig : ∃ j ∈ l, N ≤ j := by
    by_contra! hb
    exact hs' ⟨⟨l,hl,he,hb⟩,hn⟩
  obtain ⟨j,hj,hj'⟩ := hbig
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hj
  have hd : (a ++ b).length = d := by simp at hl ⊢; omega
  have hab : total g (a++b) = s - g j := by
    simp only [total_append,total_cons] at he ⊢
    linarith
  have ht' : s - g j = t := hPQ hs (hN j hj').1 ⟨a++b,hd,hab⟩
  have hf := List.count_eq_zero.mpr ((hN j hj').2 _ hd (hab.trans ht'))
  refine ⟨j,by linarith,?_⟩
  simp only [List.count_append,List.count_cons_self] at hf ⊢
  omega

theorem Approach.extend (h : Approach g) (ht : Good g d t) :
    ∀ᶠ k in atTop, Good g (d+1) (t+g k) ∧ Once g (d+1) (t+g k) k := by
  have hh := h.limit.const_add t
  have hb : (d:ℝ) < t+1 := ht.2
  filter_upwards [hh.eventually (h.peel ht.1).eventually_nhds,hh.eventually_const_lt hb]
    with k hk hk'
  have hn : t+g k ≠ t+1 := (add_lt_add_right (h.hi k) t).ne
  refine ⟨⟨?_,by push_cast; linarith⟩,?_⟩
  · filter_upwards [hk,h.single t k,tendsto_id.eventually_ne hn] with u hu hu' hn'
    rintro ⟨l,hl,he⟩
    obtain ⟨j,hj,_⟩ := hu hn' l hl he
    rwa [hu' j hj] at hj
  intro l hl he
  obtain ⟨j,hj,hc⟩ := hk.self_of_nhds hn l hl he
  exact (h.inj (add_left_cancel hj)) ▸ hc

end QGCT.Jets
