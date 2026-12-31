module

public import QGCT.Gap.IsolationInputs

/-!
# Accounting for one physical binary gate

If one operand is constant on the rejected rows, a live
output agrees with the other operand whenever all earlier
alarms are quiet. The gate can be suppressed without any
change of orientation.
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

variable {ρ : Slice n r} {q' : Program signature r k} {u v w : Wire r}
  {G : Finset (Wire n)} {F : Bool → Bool → Bool}


local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

theorem cold_normalize : ρ.Cold (normalize x) ↔ ρ.Cold x := by
  simp [Slice.Cold,normalize]

theorem Monitor.identity (h : Monitor ρ A b q W G) (hF : F = Bool.and ∨ F = Bool.or)
    (hx : normalize x ∈ base n ∪ G) (hy : normalize y ∈ base n ∪ G) (ha : y ∈ A)
    (hc : ρ.Cold (normalize x)) (hl : ρ.Live (normalize (entry F x y))) :
    Models ρ b q W (entry F x y) := by
  have hh : ∀ s, DetectorsQuiet W s → x (ρ.map s) = x (ρ.map (ground r)) := by
    intro s hs
    simpa [normalize] using h.calm _ hx hc s hs
  have he (v : Bool) : F (x (ρ.map (ground r))) v = v := by
    have hd : ¬ρ.Cold (entry F x y) := fun hh => hl (cold_normalize.mpr hh)
    have hc := cold_normalize.mp hc
    rcases hF with rfl|rfl
    · cases hu : x (ρ.map (ground r))
      · exact (hd (fun s hs => by simp [entry,hc s hs,hu])).elim
      simp
    cases hu : x (ρ.map (ground r))
    · simp
    exact (hd (fun s hs => by simp [entry,hc s hs,hu])).elim
  have hp : ρ.Live (normalize y) := by
    intro hy
    apply hl
    apply cold_normalize.mpr
    intro s hs
    simp [entry,cold_normalize.mp hc s hs,cold_normalize.mp hy s hs]
  obtain ⟨u,hu,hw⟩ := h.live _ hy hp _ ha rfl
  exact ⟨_,hu,fun s hs => by simp [entry,hh _ hs,he,hw s hs]⟩

theorem Monitor.one (h : Monitor ρ A b q W G) (hF : F = Bool.and ∨ F = Bool.or)
    (hx : normalize x ∈ base n ∪ G) (hy : normalize y ∈ base n ∪ G)
    (ha : x ∈ A) (hb : y ∈ A)
    (hc : ¬ (ρ.Live (normalize x) ∧ ρ.Live (normalize y)))
    (hl : ρ.Live (normalize (entry F x y))) :
    Models ρ b q W (entry F x y) := by
  rcases not_and_or.mp hc with hc|hc
  · exact h.identity hF hx hy hb (by_contra hc) hl
  have he : entry F x y = entry F y x := by
    funext s
    rcases hF with rfl|rfl
    · exact Bool.and_comm _ _
    exact Bool.or_comm _ _
  rw [he] at hl ⊢
  exact h.identity hF hy hx ha (by_contra hc) hl

theorem Monitor.two (h : Monitor ρ A b q W G) (hF : F = Bool.and ∨ F = Bool.or)
    (hx : normalize x ∈ base n ∪ G) (hy : normalize y ∈ base n ∪ G)
    (ha : x ∈ A) (hb : y ∈ A)
    (hl : ρ.Live (normalize x) ∧ ρ.Live (normalize y)) :
    ∃ q' : Program signature r (m+1), available interpretation q ⊆ available interpretation q' ∧
      Models ρ b q' W (entry F x y) ∧ q'.cost bcost = q.cost bcost + 1 := by
  obtain ⟨u,hu,hw⟩ := h.live _ hx hl.1 _ ha rfl
  obtain ⟨v,hv,hv'⟩ := h.live _ hy hl.2 _ hb rfl
  obtain ⟨q',hq,hs,hc⟩ := Stock.binary hF hu hv
  exact ⟨_,hq,⟨_,hs,fun s hq' => by simp [entry,hw s hq',hv' s hq']⟩,hc⟩

def gateFee (ρ : Slice n r) (z x y : Wire n) :=
  if ρ.Live x ∧ ρ.Live y then if ρ.Live z then 1 else 2 else 0

variable {c d : ℕ}

theorem Realizes.physical (h : Realizes ρ A b G c d) (hF : Physical A z x y)
    (hx : x ∈ base n ∪ G) (hy : y ∈ base n ∪ G) (hd : Depends z x y) :
    Realizes ρ A b (insert z G) (c + gateFee ρ z x y + charged ρ A z) (d + gateFee ρ z x y) := by
  obtain ⟨F,hF,x,hx',y,hy',rfl,rfl,hz,rfl⟩ := hF
  obtain ⟨m,q,W,hm,hb,hb'⟩ := h
  unfold gateFee
  by_cases hl : ρ.Live (normalize x) ∧ ρ.Live (normalize y)
  · rw [ite_eq_left hl]
    obtain ⟨q',hq,ht,hc⟩ := hm.two hF hx hy hx' hy' hl
    by_cases he : ρ.Live (normalize (entry F x y))
    · rw [ite_eq_left he,charge_live A he]
      obtain ⟨k,q'',hq',hs,hk,hk'⟩ := ht.orient hz
      exact ⟨_,q'',_,hm.extend (hq.trans hq') he hs,by omega,by omega⟩
    rw [ite_eq_right he]
    obtain ⟨u,hu,hw⟩ := ht
    have hu' := card_insert_le u W
    exact ⟨_,q',_,hm.detect hq hu hw (by_contra he),by omega,by omega⟩
  rw [ite_eq_right hl]
  by_cases he : ρ.Live (normalize (entry F x y))
  · rw [charge_live A he]
    obtain ⟨k,q',hq,hs,hk,hk'⟩ := (hm.one hF hx hy hx' hy' hl he).orient hz
    exact ⟨_,q',_,hm.extend hq he hs,by omega,by omega⟩
  have hc := by_contra he
  exact ⟨_,q,_,hm.skip hc (hm.save hx hy hd hl hc),by omega,by omega⟩

end QGCT.Gap.PairTests.Isolation.Certificate
