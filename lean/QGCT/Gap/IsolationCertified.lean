module

public import QGCT.Gap.IsolationReadout

/-!
# Exact signed readout complexity

For any nonconstant exterior predicate, every budget for
circuits with a signed disjunctive readout translates by
exactly eleven per block. Internal negations are charged.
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


local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

variable {c d : ℕ}

theorem Proves.weaken (h : Proves a f c) (hc : c ≤ d) : Proves a f d := by
  obtain ⟨k,p,U,hu,hs,hf,hb⟩ := h
  exact ⟨k,p,U,hu,hs,hf,by omega⟩

theorem external_alarm (e : Vertex ⊕ Fin r ≃ Fin n) (W : Finset (Wire r)) :
    alarm (W.image (fun w => w ∘ right e)) = alarm W ∘ right e := by
  funext s
  have he : right e (ground n) = ground r := rfl
  simp [alarm,DetectorsQuiet,he]

theorem Precise.join (e : Vertex ⊕ Fin r ≃ Fin n) (h : Precise b g c d) :
    Precise (install e (ground 7) b) (joined e g) (c+11) (d+11) := by
  obtain ⟨k,p,U,hu,hs,rfl,hb,hb'⟩ := h
  obtain ⟨q,hq,hc⟩ := construct (p:=p) e Set.Subset.rfl
  let V := U.image (fun w => w ∘ right e)
  let z := seven ∘ left e
  let a := install e (ground 7) b
  refine ⟨_,q,insert z V,insert_nonempty _ _,?_,?_,?_⟩
  · intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · refine ⟨z,hq (Or.inl (Set.mem_singleton _)),?_⟩
      funext s
      have he : left e (shift a s) = left e s := by funext i; simp [left,a,shift,ground]
      exact congrArg seven he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨v,hv,rfl⟩ := hs u hu
    refine ⟨v ∘ right e,hq (Or.inr ⟨_,hv,rfl⟩),?_⟩
    funext s
    have he : right e (shift a s) = shift b (right e s) := by funext i; simp [right,a,shift]
    exact congrArg v he
  · rw [alarm_more,normalized_eq (show z (ground n) = false from (visible e).zero)]
    unfold V
    rw [external_alarm]
    rfl
  have hh : V.card ≤ U.card := card_image_le
  have := card_insert_le z V
  rw [hc]
  change _ ∧ p.cost bcost + 3*1 + 7*1 + _ ≤ _
  constructor <;> omega

theorem Precise.add_blocks (h : Precise b g c d) (m : ℕ) :
    Precise (origin b m) (chain g m) (c+11*m) (d+11*m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [origin,chain,Nat.mul_succ 11 m,← Nat.add_assoc c,← Nat.add_assoc d]
    exact ih.join _

theorem precise_exact (hg : g (ground r) = false) (hn : ¬ Static g) (b : BitString r)
    (m c d : ℕ) :
    Precise (origin b m) (chain g m) (c+11*m) (d+11*m) ↔ Precise b g c d := by
  refine ⟨fun h => ?_,fun h => h.add_blocks m⟩
  obtain ⟨k,j,hk,hb,hb'⟩ := refund_at hg hn h
  exact hk.weaken (by omega) (by omega)

theorem Proves.join (e : Vertex ⊕ Fin r ≃ Fin n) (h : Proves b g c) :
    Proves (install e (ground 7) b) (joined e g) (c+11) := (h.precise.join e).simple

theorem Proves.add_blocks (h : Proves b g c) (m : ℕ) :
    Proves (origin b m) (chain g m) (c+11*m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [origin,chain,Nat.mul_succ 11 m,← Nat.add_assoc]
    exact ih.join _

theorem exact (hg : g (ground r) = false) (hn : ¬ Static g) (b : BitString r) (m c : ℕ) :
    Proves (origin b m) (chain g m) (c+11*m) ↔ Proves b g c := by
  refine ⟨fun h => ?_,fun h => h.add_blocks m⟩
  obtain ⟨k,hk,hb⟩ := refund hg hn h
  exact hk.weaken (by omega)

theorem rebase (g : Wire r) (b : BitString r) (m : ℕ) :
    chain (g ∘ shift b) m = chain g m ∘ shift (origin b m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [origin,chain,chain,ih,reorient]

theorem rebased (g : Wire r) (b : BitString r) (m : ℕ) :
    chain (g ∘ shift b) m ∘ shift (origin b m) = chain g m := by
  rw [rebase]
  funext s
  simp [shift_cancel]

theorem recover (hn : ¬ Static g) (hb : g b = false) (m : ℕ) :
    ∃ k, Proves b (g ∘ shift b) k ∧ k + 11*m ≤ poolCost {chain g m} := by
  have hg : (g ∘ shift b) (ground r) = false := by
    rwa [Function.comp_apply,show shift b (ground r) = b by funext i; simp [shift,ground]]
  have hh : ¬ Static (g ∘ shift b) := by
    rintro ⟨c,hc⟩
    exact hn ⟨c,by funext s; simpa [shift_cancel] using congrFun hc (shift b s)⟩
  have h := direct (chain_ground hg m) (origin b m)
  rw [rebased] at h
  exact refund hg hh h

theorem recover_at (hn : ¬ Static g) (hb : g b = false)
    {p : Program signature (r+7*m) k} (hp : chain g m ∈ available interpretation p) :
    ∃ i j, Precise b (g ∘ shift b) i j ∧ i + 11*m ≤ k ∧ j + 11*m ≤ p.cost bcost := by
  have hg : (g ∘ shift b) (ground r) = false := by
    rwa [Function.comp_apply,show shift b (ground r) = b by funext i; simp [shift,ground]]
  have hh : ¬ Static (g ∘ shift b) := by
    rintro ⟨c,hc⟩
    exact hn ⟨c,by funext s; simpa [shift_cancel] using congrFun hc (shift b s)⟩
  have he : chain (g ∘ shift b) m ∘ shift (origin b m) ∈ available interpretation p := by
    rwa [rebased]
  exact refund_at hg hh (Precise.direct (chain_ground hg m) he)

end QGCT.Gap.PairTests.Isolation.Certificate
