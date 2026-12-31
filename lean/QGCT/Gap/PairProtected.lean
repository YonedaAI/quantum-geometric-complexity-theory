module

public import QGCT.Gap.Degree

/-!
# Protected dependence and repeated uses

Assume no primary in a specified set H can control an output gate of a
different primary's path before the first fork. A repeated
primary in H supplies one unit per use. Every other repeated
wire supplies two, as do wires outside all such paths.
Counting these units avoids expanding the circuit into a
forest of trees.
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

structure Protected (P : Net I R) (H : Finset α) : Prop where
  subset : H ⊆ I
  safe : ∀ u ∈ I, ∀ v ∈ H, u ≠ v → ∀ y z, P.Corridor u y → P.Unique y z → v ∈ P.args z → False

def Reached (P : Net I R) (x : α) := ∃ u ∈ I, Nonempty (P.Corridor u x)

def exterior (P : Net I R) := P.gates.filter fun x => ¬ P.Reached x

def capacity (P : Net I R) (H : Finset α) (x : α) :=
  if x ∈ H then if x ∈ P.forks then 1 else 0
  else if x ∈ P.forks ∨ ¬ P.Reached x then 2 else 0

@[simp] theorem mem_exterior : z ∈ P.exterior ↔ z ∈ P.gates ∧ ¬ P.Reached z := mem_filter

theorem exterior_capacity (hs : H ⊆ I) (hz : z ∈ P.exterior) (hx : x ∈ P.args z) : 1 ≤ P.capacity H x := by
  obtain ⟨hg,hn⟩ := mem_exterior.mp hz
  have hu : x ∈ P.forks ∨ ¬ P.Reached x := by
    by_cases h : x ∈ P.forks
    · exact Or.inl h
    right
    rintro ⟨u,hi,⟨hu⟩⟩
    exact hn ⟨u,hi,⟨hu.step (unique_of_not_fork (mem_users.mpr ⟨hg,hx⟩) h)⟩⟩
  rw [capacity,ite_eq_left hu]
  split
  · rename_i hi
    rw [ite_eq_left (hu.resolve_right (fun h => h ⟨x,hs hi,⟨Corridor.beginAt P (hs hi)⟩⟩))]
  decide

theorem Protected.other (hp : P.Protected H) (hi : u ∈ H) (hz : P.Unique u z)
    (hy : y ∈ P.args z) (hne : y ≠ u) : y ∉ H ∧ P.capacity H y = 2 := by
  have hn : y ∉ H := fun he => hp.safe u (hp.subset hi) y he hne.symm u z (Corridor.beginAt P (hp.subset hi)) hz hy
  refine ⟨hn,?_⟩
  have hb : y ∈ P.forks ∨ ¬ P.Reached y := by
    by_cases h : y ∈ P.forks
    · exact Or.inl h
    right
    rintro ⟨v,hv,⟨hc⟩⟩
    have he : v ≠ u := by
      rintro rfl
      have hh := (mem_insert.mp hc.start).resolve_left hne.symm
      have hl := P.lower hz.gate hy
      rcases hc.exit v hh z hz.gate hz.edge with rfl|he
      · exact lt_irrefl _ hl
      exact hl.not_ge (hc.lower _ he).le
    exact hp.safe v hv u hi he y z hc (unique_of_not_fork
      (mem_users.mpr ⟨hz.gate,hy⟩) h) hz.edge
  rw [capacity,ite_eq_right hn,ite_eq_left hb]

theorem Protected.parent (hp : P.Protected H) (hi : u ∈ H) (hz : P.Unique u z) :
    z ∉ P.exterior ∧ (∀ v ∈ H, v ∈ P.args z → v = u) ∧
      2 ≤ ∑ x ∈ P.args z, P.capacity H x := by
  have hg := hz.gate
  refine ⟨fun he => (mem_exterior.mp he).2 ⟨u,hp.subset hi,⟨(Corridor.beginAt P (hp.subset hi)).step hz⟩⟩,
    fun v hv he => by_contra fun hn => (hp.other hi hz he hn).1 hv,?_⟩
  obtain ⟨a,b,hne,ha,_⟩ := P.valid _ hg
  have hu := hz.edge
  rw [ha,mem_insert,mem_singleton] at hu
  rw [ha,sum_insert (by simpa using hne),sum_singleton]
  rcases hu with rfl|rfl
  · rw [(hp.other hi hz (show b ∈ P.args z by simp [ha]) hne.symm).2]
    omega
  rw [(hp.other hi hz (show a ∈ P.args z by simp [ha]) hne).2]
  omega

theorem capacity_sum (P : Net I R) (H : Finset α) :
    ∑ z ∈ P.gates, ∑ x ∈ P.args z, P.capacity H x =
      ∑ x ∈ P.all, P.capacity H x * P.degree x := by
  have hu (z) (hz : z ∈ P.gates) :
      ∑ x ∈ P.args z, P.capacity H x =
      ∑ x ∈ P.all, if x ∈ P.args z then P.capacity H x else 0 := by
    rw [← sum_filter,show P.all.filter (· ∈ P.args z) = P.args z by
      ext x; exact mem_filter.trans ⟨And.right,fun hx => ⟨P.source hz hx,hx⟩⟩]
  rw [sum_congr rfl hu,sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  rfl

def overload (P : Net I R) (x : α) := P.degree x - 2

theorem capacity_le (P : Net I R) (x : α) (hx : x ∈ P.all) :
    P.capacity H x * P.degree x + 2 * (if x ∈ H ∩ P.forks then 1 else 0) +
      2 * P.overload x ≤ 4 * P.excess x + 2 * (if x ∈ P.exterior then 1 else 0) := by
  have hg : x ∈ I ∨ x ∈ P.gates := P.mem_all.mp hx
  have hh : x ∈ I → P.Reached x := fun hi => ⟨x,hi,⟨Corridor.beginAt P hi⟩⟩
  simp only [capacity,overload,excess,mem_inter,mem_forks,hx,true_and,mem_exterior]
  split_ifs <;> first | omega | tauto | (have : 2 ≤ P.degree x := by tauto)
  omega

theorem capacity_upper (P : Net I R) (hs : H ⊆ I) :
    (∑ z ∈ P.gates, ∑ x ∈ P.args z, P.capacity H x) +
        2*(H ∩ P.forks).card + 2*(∑ x ∈ P.all, P.overload x) ≤
      4*(∑ x ∈ P.all, P.excess x) + 2*P.exterior.card := by
  have hh (D : Finset α) (hd : D ⊆ P.all) :
      (∑ x ∈ P.all, if x ∈ D then 1 else 0) = D.card := by
    rw [← sum_filter,show P.all.filter (· ∈ D) = D from by
      ext x; exact mem_filter.trans ⟨And.right,fun hx => ⟨hd hx,hx⟩⟩]
    simp
  have h := sum_le_sum (P.capacity_le (H:=H))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,
    hh (H ∩ P.forks) (fun _ hx => P.inp (hs (mem_inter.mp hx).1)),
    hh P.exterior (fun _ hx => P.node (mem_exterior.mp hx).1)] at h
  rw [capacity_sum]
  exact h

theorem Protected.capacity_lower (hp : P.Protected H) (ht : P.Used r) (hr : r ∉ I) :
    2*(H \ P.forks).card + 2*P.exterior.card ≤
      ∑ z ∈ P.gates, ∑ x ∈ P.args z, P.capacity H x := by
  let L := H \ P.forks
  have h (u : ↥L) : ∃ z, P.Unique u.val z := by
    obtain ⟨hi,hn⟩ := mem_sdiff.mp u.property
    obtain ⟨z,hz⟩ := ht.parent (P.inp (hp.subset hi)) (fun he => hr (he ▸ hp.subset hi))
    exact ⟨z,unique_of_not_fork hz hn⟩
  choose d hd using h
  have hl (u : ↥L) := hp.parent (mem_sdiff.mp u.property).1 (hd u)
  have hi : Function.Injective d := by
    intro u v he
    exact Subtype.ext ((hl v).2.1 u (mem_sdiff.mp u.property).1 (he ▸ (hd u).edge))
  let D := univ.image d
  have hc : D.card = L.card := by simp [D,card_image_of_injective _ hi]
  have hs : D ∪ P.exterior ⊆ P.gates := by
    intro z hz
    rcases mem_union.mp hz with he|he
    · obtain ⟨u,_,rfl⟩ := mem_image.mp he
      exact (hd u).gate
    exact (mem_exterior.mp he).1
  have he : Disjoint D P.exterior := by
    apply disjoint_left.mpr
    intro z hz
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    exact (hl u).1
  have hh (z) (hz : z ∈ D ∪ P.exterior) :
      2 ≤ ∑ x ∈ P.args z, P.capacity H x := by
    rcases mem_union.mp hz with ha|ha
    · obtain ⟨u,_,rfl⟩ := mem_image.mp ha
      exact (hl u).2.2
    obtain ⟨a,b,hne,hm,_⟩ := P.valid z (mem_exterior.mp ha).1
    have hu := sum_le_sum (s:=P.args z) (fun _ hx => exterior_capacity hp.subset ha hx)
    simpa [hm,card_pair hne] using hu
  have hw := (sum_le_sum hh).trans
    (sum_le_sum_of_subset (f := fun z => ∑ x ∈ P.args z, P.capacity H x) hs)
  rw [sum_const,card_union_of_disjoint he,hc,smul_eq_mul,add_mul,mul_comm L.card,
    mul_comm P.exterior.card] at hw
  exact hw

theorem Protected.bound (hp : P.Protected H) (ht : P.Used r) (hr : r ∉ I) :
    2*I.card + H.card + (∑ x ∈ P.all, P.overload x) ≤ 2*(P.gates.card+1) := by
  have hc := hp.capacity_lower ht hr
  have hb := P.capacity_upper hp.subset
  have he := ht.budget
  have hd : (H \ P.forks).card + (H ∩ P.forks).card = H.card :=
    card_sdiff_add_card_inter _ _
  omega

end QGCT.Gap.Net
