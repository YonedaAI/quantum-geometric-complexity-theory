module

public import QGCT.Gap.IsolationBudget

/-!
# An eleven-gate refund under restriction

For one rejected assignment to a new block the cold
fanout excess plus local losses is at least four.
The assignment may depend on the program, and works
for all orientations in its palette.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Certificate

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z : Wire n}
  {A U V : Finset (Wire n)} {a : BitString n} {p : Program signature n k}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {b : BitString r}
  {W B : Finset (Wire r)} {q : Program signature r m}

theorem pinning (ht : P.Trimmed (joined e g)) (hg : g (ground r) = false) :
    ∃ p, seven p = false ∧
      4 ≤ (∑ x ∈ coldSet (cofactor e g hg p) P, P.excess x) + losses (cofactor e g hg p) P := by
  by_contra! hn
  have hh := joined_shows e hg
  obtain ⟨B⟩ := first_exists hh ht
  obtain ⟨l,hl⟩ := B.last_exists
  have hp (p : Row) (hr : seven p = false)
      (hx : ∀ x ∈ B.fixed, Frozen e (Negative g) p x) :
      B.early = selectors ∧ losses (cofactor e g hg p) P = 0 := by
    have he := B.many ht hh
    have hu : B.early.card ≤ ∑ x ∈ coldSet (cofactor e g hg p) P, P.excess x := by
      rw [← B.size ht hh]
      have hs : B.fixed ⊆ coldSet (cofactor e g hg p) P :=
        fun _ hx' => mem_filter.mpr ⟨(Net.mem_forks.mp (B.forks ht hx')).1,hx _ hx'⟩
      apply le_trans _ (sum_le_sum_of_subset (f:=P.excess) hs)
      simpa using sum_le_sum (s:=B.fixed) (fun _ hx => Net.fork_excess (B.forks ht hx))
    have := hn p hr
    exact ⟨B.three ht hh (by omega),by omega⟩
  have he := (hp (ground 7) seven_zero (B.zero ht hh)).1
  have hc : Clean P e (Negative g) l := by
    intro p h z hz x hx y hy hf hu
    have hb := (hp p h.1 (First.favored ht hh he hl h)).2
    exact lossless hb hz hx hy hf hu
  have hu := (favored_excess ht hh hl.1).trans
    (sum_le_sum_of_subset (f:=P.excess) (isolated hg hc))
  have := hn (ground 7) seven_zero
  omega

theorem refund_one_at {c d : ℕ} (hg : g (ground r) = false) (ha : ∃ s, g s = true)
    (h : Precise (install e (ground 7) b) (joined e g) c d) :
    ∃ k j, Precise b g k j ∧ k + 11 ≤ c ∧ j + 11 ≤ d := by
  obtain ⟨s,ha⟩ := ha
  have hu : ∃ s, joined e g s = true := ⟨install e (ground 7) s,by simp [ha]⟩
  obtain ⟨A,hp,T,ht,hA,hA'⟩ := diagram_at h hu
  obtain ⟨p,hr,hx⟩ := pinning ht hg
  let ρ := cofactor e g hg p
  have he : joined e g ∘ ρ.map = g := by funext s; simp [ρ,cofactor,hr]
  have hs : Supported ρ (Negative (joined e g)) :=
    fun a ha => (congrFun he a).trans ha
  have hq : Aligned ρ (install e (ground 7) b) b := by
    intro j
    simp [ρ,cofactor]
  obtain ⟨k,j,hk,hb,hb'⟩ := detector T hs hp hq ht.output he (fun _ => Iff.rfl) ⟨_,ha⟩
  have hh := cofactor_charge hg ht p
  dsimp only at hh
  unfold ρ at hb hb'
  exact ⟨k,j,hk,by omega,by omega⟩

def origin (b : BitString r) : (m : ℕ) → BitString (r+7*m)
  | 0 => b
  | m+1 => install (next (r+7*m)) (ground 7) (origin b m)

theorem chain_ground (hg : g (ground r) = false) (m : ℕ) :
    chain g m (ground (r+7*m)) = false := by
  induction m with
  | zero => exact hg
  | succ m ih => rw [chain]; exact (joined_shows _ ih).zero

theorem refund_at {c d : ℕ} (hg : g (ground r) = false) (hn : ¬ Static g)
    (h : Precise (origin b m) (chain g m) c d) :
    ∃ k j, Precise b g k j ∧ k + 11*m ≤ c ∧ j + 11*m ≤ d := by
  induction m generalizing c d with
  | zero => exact ⟨c,d,h,le_rfl,le_rfl⟩
  | succ m ih =>
    rw [origin,chain] at h
    obtain ⟨k,l,hk,hb,hb'⟩ := refund_one_at (chain_ground hg m)
      (nonstatic_values (chain_nonstatic hn m) true) h
    obtain ⟨j,i,hj,hk',hl'⟩ := ih hk
    exact ⟨j,i,hj,by omega,by omega⟩

theorem refund_one {c : ℕ} (hg : g (ground r) = false) (ha : ∃ s, g s = true)
    (h : Proves (install e (ground 7) b) (joined e g) c) :
    ∃ k, Proves b g k ∧ k + 11 ≤ c := by
  obtain ⟨k,j,hk,hb,_⟩ := refund_one_at hg ha h.precise
  exact ⟨_,hk.simple,hb⟩

theorem refund {c : ℕ} (hg : g (ground r) = false) (hn : ¬ Static g)
    (h : Proves (origin b m) (chain g m) c) :
    ∃ k, Proves b g k ∧ k + 11*m ≤ c := by
  obtain ⟨k,j,hk,hb,_⟩ := refund_at hg hn h.precise
  exact ⟨_,hk.simple,hb⟩

end QGCT.Gap.PairTests.Isolation.Certificate
