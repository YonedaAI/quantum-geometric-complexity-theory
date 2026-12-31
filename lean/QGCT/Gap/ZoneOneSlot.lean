module

public import QGCT.Gap.ZoneStar

/-!
# A sharp requirement for reusable empty slots

The width-d star family cannot fill every slot in any nonempty
batch. One additional empty slot, returned empty, suffices for
every batch size.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Zone.Star

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {D : Set (Pool n)} {p q : Pool n → ℚ} {r a : ℚ}

open Balance (paid mem_paid paid_inputs)

variable {i j : Fin d}

theorem extend_one (hs : (paid S).card < d) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    Run (moves (narrow n d)) {S} {insert (applyGate o v) S} 1 := by
  have hp : paid (insert (applyGate o v) S) ⊆ insert (applyGate o v) (paid S) := by
    intro f he
    obtain ⟨hf,hi⟩ := (mem_paid _ _).mp he
    exact mem_insert.mpr ((Set.mem_insert_iff.mp hf).imp_right fun h =>
      (mem_paid _ _).mpr ⟨h,hi⟩)
  have hg : insert (applyGate o v) S ∈ narrow n d :=
    ((card_le_card hp).trans (card_insert_le _ _)).trans hs
  exact Run.single (Batch.gate S o v) (mem_moves.mpr
    ⟨(mem_rules _).mpr (.inr (.inr (.inr ⟨S,o,v,hv,rfl⟩))),kept_one.mpr hs.le,kept_one.mpr hg⟩)

theorem single (hd : 2 ≤ d) (i : Fin d) :
    Run (moves (narrow (d+1) d)) {∅} {{arm i}} 2 := by
  let n := d+1
  have hr := narrow_down n d
  have hs : Run (moves (narrow n d)) {∅} {inputs n} 0 :=
    Run.single (seed n) (mem_moves.mpr
      ⟨(mem_rules _).mpr (.inl rfl),kept_one.mpr hr.empty,kept_one.mpr hr.initial⟩)
  let u : BooleanFunction (d+1) := fun x => x 0 && x i.succ
  let v : Fin (signature.Arity Op.and) → BooleanFunction (d+1) :=
    fun j x => if j.val = 0 then x 0 else x i.succ
  have hv (j) : v j ∈ inputs (d+1) := by
    by_cases he : j.val = 0
    · exact ⟨0,funext fun x => by simp only [v,he,ite_true]⟩
    exact ⟨i.succ,funext fun x => by simp only [v,he,ite_false]⟩
  have h₁ : Run (moves (narrow n d)) {inputs n} {insert u (inputs n)} 1 :=
    extend_one (by rw [paid_inputs,card_empty]; omega) .and v hv
  have hb : (paid (insert u (inputs n))).card < d := by
    have hp : paid (insert u (inputs n)) ⊆ {u} := by
      intro f he
      obtain ⟨hf,hi⟩ := (mem_paid _ _).mp he
      exact mem_singleton.mpr ((Set.mem_insert_iff.mp hf).resolve_right hi)
    exact lt_of_le_of_lt (card_le_card hp) (by rw [card_singleton]; omega)
  let S := insert (arm i) (insert u (inputs n))
  have h₂ : Run (moves (narrow n d)) {insert u (inputs n)} {S} 1 :=
    extend_one hb .not (fun _ => u) (fun _ => Set.mem_insert _ _)
  have hh : S ∈ narrow n d := by
    have hp : paid S ⊆ {arm i,u} := by
      intro f he
      obtain ⟨hf,hi⟩ := (mem_paid _ _).mp he
      exact mem_insert.mpr ((Set.mem_insert_iff.mp hf).imp_right fun hx =>
        mem_singleton.mpr ((Set.mem_insert_iff.mp hx).resolve_right hi))
    exact (card_le_card hp).trans ((card_le_two).trans hd)
  have he : ({arm i} : Pool n) ⊆ S := Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  exact ((hs.trans h₁).trans h₂).trans (discard_run hh (hr.lower hh he) he)

theorem buffered (hd : 2 ≤ d) (N : ℕ) :
    Buffered (narrow (d+1) d) (family d : Pool (d+1)) 1 N (N*(2*d)) := by
  have hf : (family d : Pool (d+1)) ∈ narrow (d+1) d := by
    change (paid _).card ≤ _
    rw [paid_family,size]
  have hr := assemble (c:=2) (narrow_down (d+1) d) (family d) hf (fun f he => by
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact single hd i)
  have h₁ : Run (moves (narrow (d+1) d)) ({∅}+1 • {∅})
      ({∅}+1 • {(family d : Pool (d+1))}) (2*d) := by
    simpa only [one_smul,size,Nat.mul_comm d 2] using hr
  simpa only [Buffered,one_smul,mul_one] using h₁.iterate N

theorem sharp (hd : 2 ≤ d) (hn : 0 < N) :
    Buffered (narrow (d+1) d) (family d : Pool (d+1)) 1 N (N*(2*d)) ∧
    ¬∃ c, Buffered (narrow (d+1) d) (family d : Pool (d+1)) 0 N c := by
  refine ⟨buffered hd N,?_⟩
  rintro ⟨c,hc⟩
  exact impossible (d:=d) (by omega) hn c (by simpa only [Buffered,zero_smul,zero_add] using hc)

end QGCT.Gap.Library.Zone.Star
