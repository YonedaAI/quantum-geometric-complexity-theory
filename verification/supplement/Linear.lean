module

public import QGCT.Supplement.Joint
import all Mathlib.Topology.MetricSpace.Pseudo.Defs
import all CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime

/-!
# Pricing two crossing tables by the lengths of their source keys

The input bit at each cut is fixed, so an entry in the return table
does not need to encode it. We count distinct state and work pairs
using variable length strings. This removes a logarithm from the
description bound, while retaining the original input deadline.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Finset

namespace QGCT.SourceLength

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First QGCT.Compact
open QGCT.Transit (pool limited)
open QGCT.Catalog.Split (span)

/- A list of distinct strings cannot save many bits below a fixed
length. Count the deficit one layer at a time. -/
lemma short {α : Type} (s : Finset α) (code : α → Bits)
    (hc : Set.InjOn code ↑s) (k : ℕ) :
    (s.filter (fun a => (code a).length ≤ k)).card ≤ 2^(k+1) := by
  rw [←card_range (2^(k+1))]
  apply card_le_card_of_injOn (fun a => Ladner.index (code a))
  · intro x hx
    have h := (Ladner.index_add_two_le (code x)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.add_le_add_right (mem_filter.mp hx).2 1))
    exact mem_range.mpr (by dsimp; omega)
  intro a ha b hb e
  apply hc (mem_filter.mp ha).1 (mem_filter.mp hb).1
  simpa only [Ladner.word_index] using congrArg Ladner.word e

theorem deficit {α : Type} (s : Finset α) (code : α → Bits)
    (hc : Set.InjOn code ↑s) (k : ℕ) :
    (∑ a ∈ s, (k - (code a).length)) + 2 ≤ 2^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : (∑ a ∈ s, (k+1 - (code a).length)) =
        (∑ a ∈ s, (k - (code a).length)) + (s.filter (fun a => (code a).length ≤ k)).card := by
      rw [card_filter, ← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      split <;> omega
    rw [he,pow_succ]
    have := short s code hc k
    omega

lemma power (k : ℕ) : 2*k ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k = 0
    · subst k; decide
    rw [pow_succ]
    omega

lemma row_capacity {u b l r : ℕ} (hf : feasible b l r) (hs : l + r ≤ u) :
    2*b ≤ (u+1)*(Nat.log 2 (u+1)+2) := by
  let k := Nat.log 2 (u+1)
  have hpow : 2*u+3 ≤ 2^(k+2) := by
    have h : u+1 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ]
    omega
  have first : b ≤ (k+2)*(l+1) := by
    rw [←Nat.pow_le_pow_iff_right (by decide : 1 < 2),pow_mul]
    exact hf.1.trans (Nat.pow_le_pow_left (by omega) _)
  have second : b ≤ (k+2)*r := by
    rw [←Nat.pow_le_pow_iff_right (by decide : 1 < 2),pow_mul]
    exact hf.2.trans (Nat.pow_le_pow_left (by omega) _)
  rw [mul_comm (u+1)]
  exact (show 2*b ≤ (k+2)*(l+1+r) by rw [mul_add];omega).trans
    (Nat.mul_le_mul_left _ (by omega))

theorem lane_code {α : Type} (s : Finset α) (code : α → Bits)
    (hc : Set.InjOn code ↑s) {b l r : ℕ} (hf : feasible b l r) (hs : l+r ≤ s.card) :
    16*b ≤ 4*(∑ a ∈ s, (2*(code a).length+9)) + 20 := by
  let k := Nat.log 2 (s.card+1)
  have h : 2*b ≤ (s.card+1)*(k+2) := row_capacity hf hs
  have h₁ : 2^k ≤ s.card+1 := Nat.pow_log_le_self _ (by omega)
  have h₂ := (power k).trans h₁
  have h₃ := deficit s code hc k
  rw [pow_succ] at h₃
  have hd : s.card*k ≤ (∑ a ∈ s, (code a).length) + (∑ a ∈ s, (k - (code a).length)) := by
    rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ _ => by omega
  rw [add_mul,mul_add] at h
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul]
  omega

def pack (n : ℕ) (t : Bits) : Bits := List.replicate n true ++ (false::t)

lemma pack_inj {n m : ℕ} {s t : Bits} (h : pack n s = pack m t) : n = m ∧ s = t := by
  induction n generalizing m with
  | zero =>
    cases m <;> simp [pack,List.replicate_succ] at h
    exact ⟨rfl,h⟩
  | succ n ih =>
    cases m with
    | zero => simp [pack,List.replicate_succ] at h
    | succ m =>
      change (List.replicate (n+1) true ++ false :: s) =
          (List.replicate (m+1) true ++ false :: t) at h
      rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append] at h
      obtain ⟨he,hu⟩ := ih (List.cons.inj h).2
      exact ⟨congrArg Nat.succ he,hu⟩

/-- Within one cut the input symbol is known. Retain only the control
and the unmodified tail used to read the work symbols. -/
def trimKey (v : Bits) := pack (undelimit v).length (dropDelimited (dropDelimited v))
def payload (w : Bits) := trimKey (undelimit w)

lemma trim_inj {v w : Bits} (h : trimKey v = trimKey w)
    (hs : (keyDecoder.decode v).input = (keyDecoder.decode w).input) :
    keyDecoder.decode v = keyDecoder.decode w := by
  obtain ⟨he,ht⟩ := pack_inj h
  change symDecoder.decode (undelimit (dropDelimited v)) =
      symDecoder.decode (undelimit (dropDelimited w)) at hs
  change (⟨(undelimit v).length,_,_⟩ : Key) = ⟨(undelimit w).length,_,_⟩
  simp only [he,ht,hs]

lemma trim_size {v : Bits} {n : ℕ} (h : (keyDecoder.decode v).input = some n) :
    (trimKey v).length + 2 + 2*n ≤ v.length := by
  change symDecoder.decode (undelimit (dropDelimited v)) = some n at h
  have ht := sym_size h
  have hy := length_undelimit_add_dropDelimited_le (dropDelimited v)
  have hz := rest_cost v (by omega)
  simp only [trimKey,pack,List.length_append,List.length_cons,List.length_replicate]
  omega

lemma payload_size {w : Bits} {n : ℕ} (h : (row w).1.input = some n) (hl : Live (row w).2) :
    2*(payload w).length + 9 + 4*n ≤ w.length := by
  have hk := trim_size (v:=undelimit w) h
  have ha := act_size (dropDelimited w) hl
  have hw := rest_cost w (by omega)
  unfold payload
  omega

variable {d : Desc} {n b : ℕ}

/-- Pick one raw row for each entry. The bound below allows repeated
raw strings and different noncanonical encodings of a single entry. -/
def raw (v : List Bits) (r : Entry) : Bits :=
  if h : ∃ w ∈ v, row w = r then h.choose else []

lemma raw_spec {v : List Bits} {r : Entry} (hr : r ∈ v.map row) :
    raw v r ∈ v ∧ row (raw v r) = r := by
  have h := List.mem_map.mp hr
  rw [raw,dite_eq_left h]
  exact h.choose_spec

lemma inject {v : List Bits} (hv : d.table = v.map row) :
    Set.InjOn (raw v) ↑d.table.toFinset := by
  intro a ha r hr e
  have h₁ := (raw_spec (hv ▸ List.mem_toFinset.mp ha : a ∈ v.map row)).2
  have h₂ := (raw_spec (hv ▸ List.mem_toFinset.mp hr : r ∈ v.map row)).2
  exact h₁.symm.trans ((congrArg row e).trans h₂)

lemma encoding {v : List Bits} (hv : d.table = v.map row) :
    Set.InjOn (payload ∘ raw v) ↑(bucket d n) := by
  intro a ha r hr e
  obtain ⟨ha,hi,hk,_⟩ := mem_filter.mp ha
  obtain ⟨hr,hu,ht,_⟩ := mem_filter.mp hr
  have h₁ := (raw_spec (hv ▸ List.mem_toFinset.mp ha : a ∈ v.map row)).2
  have h₂ := (raw_spec (hv ▸ List.mem_toFinset.mp hr : r ∈ v.map row)).2
  have h₃ : (row (raw v a)).1 = (row (raw v r)).1 := by
    apply trim_inj e
    exact ((congrArg (fun k : Entry => k.1.input) h₁).trans hi).trans
      (hu.symm.trans (congrArg (fun k : Entry => k.1.input) h₂.symm))
  rw [h₁,h₂] at h₃
  rw [h₃,ht] at hk
  exact (Option.some.inj hk).symm

lemma raw_budget (v : List Bits) (hv : d.table = v.map row) :
    (∑ a ∈ d.table.toFinset, (raw v a).length) ≤ (v.map List.length).sum := by
  have hs : d.table.toFinset.image (raw v) ⊆ v.toFinset := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact List.mem_toFinset.mpr (raw_spec (hv ▸ List.mem_toFinset.mp ha : a ∈ v.map row)).1
  have h := sum_le_sum_of_subset (f:=List.length) hs
  rw [sum_image (inject hv)] at h
  refine h.trans ?_
  clear hs h hv
  induction v with
  | nil => simp
  | cons w v ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases hw : w ∈ v.toFinset
    · rw [insert_eq_of_mem hw]
      omega
    rw [sum_insert hw]
    exact Nat.add_le_add_left ih _

lemma lane_price {v : List Bits} (hv : d.table = v.map row)
    (hf : feasible b (neg d n) (pos d n)) :
    16*b + 4*(bucket d n).card*(4*n) ≤
      4*(∑ a ∈ bucket d n, (raw v a).length) + 20 := by
  have h₁ := lane_code (bucket d n) (payload ∘ raw v) (encoding hv) hf (both_lanes d n)
  have h₂ : (∑ a ∈ bucket d n, (2*((payload ∘ raw v) a).length + 9 + 4*n)) ≤
      ∑ a ∈ bucket d n, (raw v a).length := by
    apply sum_le_sum
    intro a ha
    obtain ⟨ha,hi,_,hl⟩ := mem_filter.mp ha
    have he := (raw_spec (hv ▸ List.mem_toFinset.mp ha : a ∈ v.map row)).2
    rw [←he] at hi hl
    exact payload_size hi hl
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h₂
  rw [mul_assoc 4]
  omega

lemma width_three (hf : feasible b (neg d 1) (pos d 1)) (hb : 3 ≤ b) :
    3 ≤ (bucket d 1).card := by
  let l := neg d 1
  let r := pos d 1
  have h : 3 ≤ l+r := by
    have h₁ : 8 ≤ (2*r+3)^(l+1) := (Nat.pow_le_pow_right (by decide : 0<2) hb).trans hf.1
    have h₂ : 8 ≤ (2*l+3)^r := (Nat.pow_le_pow_right (by decide : 0<2) hb).trans hf.2
    by_contra! h
    have hl : l ≤ 2 := by omega
    have hr : r ≤ 2 := by omega
    interval_cases l <;> interval_cases r <;> omega
  exact h.trans (both_lanes d 1)

theorem two_prices {v : List Bits} (hv : d.table = v.map row) (hb : 3 ≤ b)
    (h₀ : feasible b (neg d 0) (pos d 0)) (h₁ : feasible b (neg d 1) (pos d 1)) :
    32*b + 8 ≤ 4 * (v.map List.length).sum := by
  have h := lane_price hv h₀
  have k := lane_price hv h₁
  have hp := width_three h₁ hb
  have hs : bucket d 0 ∪ bucket d 1 ⊆ d.table.toFinset :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hh := (sum_le_sum_of_subset (f:=fun a => (raw v a).length) hs).trans (raw_budget v hv)
  rw [sum_union (separate _)] at hh
  omega

variable {i m : ℕ}

/-- A uniform finite bound. The clock estimate is derived from the index.
There is no upper bound on the number of work tapes or states. -/
theorem price (h : Matches sat m i) (hl : limited (descAt i)) (hm : span b 0 ≤ m) :
    32*b + 8 ≤ (Ladner.word i).length := by
  have ha : 4 ≤ span b 0 := by unfold span; omega
  have hh := restrict sat m h (ha.trans hm)
  have hp := QGCT.FinerPool.ten hh
  by_contra! hc
  have hb : 3 ≤ b := by omega
  have hi : 2 ≤ i := by
    have := Ladner.length_word_lt i
    omega
  have hs : 2*(pool (descAt i)).card+3 ≤ 2*span b 0+2 := by unfold span; omega
  have ht : (2*(pool (descAt i)).card+3)*(span b 0+2) ≤ Ladner.clock i (span b 0) := by
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < 2*span b 0+2) hi)
    rw [pow_two]
    exact Nat.mul_le_mul hs (by omega)
  have h₀ := limits h hl hm ht (n:=0) (low b)
  have h₁ := limits h hl hm ht (n:=1) (high b)
  let x := undelimit (Ladner.word i)
  let y := dropDelimited (dropDelimited x)
  have hv : (descAt i).table = (frames y).map row := rfl
  have hw := two_prices hv hb h₀ h₁
  have h₂ := sizes y
  have h₃ : y.length ≤ x.length :=
    (Turing.MultiTapeTM.length_dropDelimited_le _).trans (Turing.MultiTapeTM.length_dropDelimited_le _)
  have h₄ : 2*x.length ≤ (Ladner.word i).length :=
    (Nat.le_add_right _ _).trans (length_undelimit_add_dropDelimited_le _)
  omega

/-- In terms of the input horizon, the description itself must pay
at least two bits per bit of the input, up to an absolute constant. -/
theorem linear (h : Matches sat m i) (hl : limited (descAt i)) :
    2*m ≤ (Ladner.word i).length + 98 := by
  by_cases hm : 38 ≤ m
  · have hp := price h hl (b:=(m-38)/16) (by unfold span; omega)
    omega
  omega

theorem failure (i : ℕ) (hl : limited (descAt i)) :
    ∃ x : List Bool, x.length ≤ (Ladner.word i).length / 2 + 50 ∧
      ¬ (pIndexed (i,x) = true ↔ cnfDecoder.decode x ∈ SAT) := by
  by_contra! hx
  have h : Matches sat ((Ladner.word i).length / 2 + 50) i := by
    intro x h
    rw [sat_language]
    exact hx x h
  have ha := linear h hl
  omega

end QGCT.SourceLength
