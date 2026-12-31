module

public import QGCT.Gap.PairRigid

/-!
# The two consumers of a repeated robust input

Both consumers must combine it with a different
repeated robust input. Each result has one user,
with a fresh single-use robust input on the other side.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Net

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {α : Type} [DecidableEq α]
variable {I : Finset α} {R : α → α → α → Prop} {P : Net I R} {u x y z r : α}

variable {H : Finset α}

theorem other_arg (hz : z ∈ P.gates) (hx : x ∈ P.args z) :
    ∃ y, y ≠ x ∧ P.args z = {x,y} := by
  obtain ⟨a,b,hne,he,_⟩ := P.valid z hz
  rw [he,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨_,hne.symm,he⟩
  exact ⟨_,hne,by ext; simp [he,or_comm]⟩

theorem capacity_one : P.capacity H x = 1 ↔ x ∈ H ∧ x ∈ P.forks := by
  unfold capacity
  split_ifs <;> simp_all

theorem reached_primary (P : Net I R) (hx : x ∈ I) : P.Reached x :=
  ⟨x,hx,⟨Corridor.beginAt P hx⟩⟩

structure Arm (P : Net I R) (H : Finset α) (x d : α) where
  peer : α
  port : α
  outer : α
  inner : d ∈ P.exterior
  different : peer ≠ x
  peer_mem : peer ∈ H
  repeated : peer ∈ P.forks
  args : P.args d = {x,peer}
  privateEdge : P.Unique d outer
  primary : port ∈ H
  ordinary : port ∉ P.forks
  inputEdge : P.Unique port outer
  args_outer : P.args outer = {d,port}

namespace Saturated

variable (h : P.Saturated H r)
include h

theorem exterior_input (hz : z ∈ P.exterior) (hx : x ∈ P.args z) : x ∈ H ∧ x ∈ P.forks := by
  obtain ⟨hg,hn⟩ := mem_exterior.mp hz
  have hh : (H \ P.forks) ∩ P.args z = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨hi,he⟩ := mem_inter.mp hu
    obtain ⟨hm,hf⟩ := mem_sdiff.mp hi
    have hv := unique_of_not_fork (mem_users.mpr ⟨hg,he⟩) hf
    exact (h.guarded.parent hm hv).1 hz
  have he := h.gate_eq hg
  obtain ⟨y,hy,ha⟩ := other_arg hg hx
  have hv := exterior_capacity h.guarded.subset hz hx
  have hw := exterior_capacity h.guarded.subset hz (show y ∈ P.args z by simp [ha])
  rw [demand,spent,ite_eq_left hz,hh,ha,card_empty,sum_insert (by simpa using hy.symm),
    sum_singleton] at he
  exact capacity_one.mp (by omega)

theorem paid_user (hz : z ∈ P.gates) (hx : x ∈ P.args z)
    (hu : 0 < P.capacity H x) (hn : z ∉ P.exterior) :
    ∃ v, v ∈ H ∧ v ∉ P.forks ∧ P.Unique v z ∧ P.args z = {x,v} ∧ P.capacity H x = 2 := by
  have he := h.gate_eq hz
  have hl : 0 < P.spent H z :=
    hu.trans_le (single_le_sum (f:=P.capacity H) (fun _ _ => Nat.zero_le _) hx)
  rw [demand,ite_eq_right hn] at he
  have hm : ((H \ P.forks) ∩ P.args z).Nonempty := card_pos.mp (by omega)
  obtain ⟨v,hv⟩ := hm
  obtain ⟨hi,hg⟩ := mem_inter.mp hv
  obtain ⟨hh,hf⟩ := mem_sdiff.mp hi
  have hv' := unique_of_not_fork (mem_users.mpr ⟨hz,hg⟩) hf
  have hne : x ≠ v := fun hd => by subst x; simp [capacity,hh,hf] at hu
  obtain ⟨y,_,ha⟩ := other_arg hz hx
  have hy : v = y := by
    rw [ha,mem_insert,mem_singleton] at hg
    exact hg.resolve_left hne.symm
  subst y
  exact ⟨v,hh,hf,hv',ha,(h.guarded.other hh hv' hx hne).2⟩

theorem fork_arm (hx : x ∈ H) (hf : x ∈ P.forks) {d : α} (hd : d ∈ P.users x) :
    Nonempty (P.Arm H x d) := by
  obtain ⟨hg,he⟩ := mem_users.mp hd
  have ha : d ∈ P.exterior := by
    by_contra hn
    have hu := (capacity_one (P:=P) (H:=H) (x:=x)).mpr ⟨hx,hf⟩
    obtain ⟨_,_,_,_,_,hp⟩ := h.paid_user hg he (by omega) hn
    omega
  obtain ⟨y,hy,hpair⟩ := other_arg hg he
  obtain ⟨hi,hr⟩ := h.exterior_input ha (show y ∈ P.args d by simp [hpair])
  have hd' := h.exterior_degree ha
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (P.users d).card by change 0 < P.degree d; omega)
  obtain ⟨hk,hu⟩ := mem_users.mp hz
  have hw : d ∉ P.forks := fun hn => by have := h.fork_degree hn; omega
  have hn : z ∉ P.exterior := fun hm => hw (h.exterior_input hm hu).2
  have hh : 0 < P.capacity H d := by
    have hf : d ∉ H := fun hm => P.fresh _ hg (h.guarded.subset hm)
    simp [capacity,hf,(mem_exterior.mp ha).2]
  obtain ⟨v,hv,hf,hv',hb,_⟩ := h.paid_user hk hu hh hn
  exact ⟨⟨y,v,z,ha,hy,hi,hr,hpair,unique_of_not_fork hz hw,hv,hf,hv',hb⟩⟩

theorem arms (hx : x ∈ H) (hf : x ∈ P.forks) :
    ∃ d e, d ≠ e ∧ P.users x = {d,e} ∧ Nonempty (P.Arm H x d) ∧ Nonempty (P.Arm H x e) := by
  obtain ⟨d,e,hne,he⟩ := card_eq_two.mp (h.fork_degree hf)
  exact ⟨d,e,hne,he,h.fork_arm hx hf (by simp [he]),h.fork_arm hx hf (by simp [he])⟩

end Saturated

end QGCT.Gap.Net
