module

public import QGCT.Fourth.Horizon
import all Mathlib.Topology.MetricSpace.Pseudo.Defs
import all CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime
public import QGCT.Supplement.Pool

/-!
# Work-tape costs with erasure

An edit that erases a symbol is distinguishable from no write. Its
optional symbol field contains a bit even when the new symbol is blank.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Finset

namespace QGCT.TapePrice

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First QGCT.Fourth
open QGCT.Transit (Edit limited)
variable {d : Desc} {r : Entry} {i t : ℕ}

def cost (e : Edit) : ℕ :=
  (if e.1 = none then 0 else if e.1 = some none then 2 else 4) +
    (if e.2 = 0 then 0 else 2)

def expense (a : Act) := (a.workTapes.map cost).sum
def work (d : Desc) := ∑ r ∈ d.table.toFinset, expense r.2

theorem edit_le (w : Bits) : cost (tapeActDecoder.decode w) ≤ w.length := by
  have hm : (if (tapeActDecoder.decode w).1 = none then 0
              else if (tapeActDecoder.decode w).1 = some none then 2 else 4) ≤
      2 * (undelimit w).length := by
    change (if (Decoder.option symDecoder).decode (undelimit w) = none then 0
              else if (Decoder.option symDecoder).decode (undelimit w) = some none
                then 2 else 4) ≤ _
    cases undelimit w with
    | nil => decide
    | cons b v =>
      cases v with
      | nil => change 2 ≤ 2 * 1; omega
      | cons c u => simp only [List.length_cons]; split_ifs <;> omega
  have he := length_undelimit_add_dropDelimited_le w
  rw [cost]
  split_ifs at hm ⊢ <;> try omega
  all_goals
    have hn : dropDelimited w ≠ [] := by
      intro h
      have hs : (tapeActDecoder.decode w).2 = signDecoder.decode (dropDelimited w) := rfl
      rw [h] at hs
      change _ = 0 at hs
      contradiction
    have := head_cost w hn
    have := List.length_pos_iff.mpr hn
    omega

theorem inside_le (w : Bits) :
    2 * expense (actDecoder.decode w) ≤ (undelimit (dropDelimited w)).length := by
  unfold expense
  change 2*((((frames _).map tapeActDecoder.decode)).map cost).sum ≤ _
  rw [List.map_map]
  exact (Nat.mul_le_mul_left 2 (List.sum_le_sum
    (f:=cost ∘ tapeActDecoder.decode) (g:=List.length)
    (fun v _ => edit_le v))).trans (sizes _)

def movement (a : Act) := if a.inputTape = 0 then 0 else 2
def overhead (a : Act) := extra a + 4 * expense a

def successor (a : Act) := a.state.getD 0

theorem suffix_le (w : Bits) (h : Live (actDecoder.decode w)) :
    2 + extra (actDecoder.decode w) + successor (actDecoder.decode w) ≤
      (dropDelimited (dropDelimited w)).length := by
  cases hs : (actDecoder.decode w).state with
  | none =>
    simpa only [successor,hs,Option.getD_none,Nat.add_zero] using suffix w h
  | some n =>
    let v := dropDelimited (dropDelimited w)
    suffices 2 + extra (actDecoder.decode w) + n ≤ v.length by
      simpa only [successor,hs,Option.getD_some] using this
    change symDecoder.decode (dropDelimited v) = some n at hs
    have hn := sym_size hs
    have hv := rest_cost v (by omega)
    rw [extra]
    split
    next he =>
      change symDecoder.decode (undelimit v) = some 1 at he
      have hu := sym_size he
      omega
    omega

theorem live_size (w : Bits) (h : Live (actDecoder.decode w)) :
    4 + movement (actDecoder.decode w) + successor (actDecoder.decode w) +
      overhead (actDecoder.decode w) ≤ w.length := by
  have h₁ := suffix_le w h
  have h₂ := rest_cost (dropDelimited w) (by omega)
  have h₃ := rest_cost w (by omega)
  have h₄ := inside_le w
  unfold overhead movement
  split
  · omega
  next hn =>
    have he : undelimit w ≠ [] := by
      change signDecoder.decode (undelimit w) ≠ 0 at hn
      intro h'
      rw [h'] at hn
      exact hn rfl
    have := List.length_pos_iff.mpr he
    omega

theorem inactive_size (w : Bits) (h : ¬Live (actDecoder.decode w)) :
    overhead (actDecoder.decode w) ≤ w.length := by
  have h₀ := length_undelimit_add_dropDelimited_le (dropDelimited w)
  have h₁ := Turing.MultiTapeTM.length_dropDelimited_le w
  have h₂ := inside_le w
  rw [overhead,extra,ite_eq_right (by intro he;exact h (.inr (by rw [he];simp)))]
  omega

open QGCT.FinerPool (workCost sourceCost keyCost symbolCost key_charge)
open QGCT.Transit (origin)

def rowCost (r : Entry) :=
  if Live r.2 then 5 + sourceCost (origin r) + keyCost r.1 +
    movement r.2 + successor r.2 else 0

def bill (r : Entry) := rowCost r + overhead r.2

def rows (d : Desc) := ∑ r ∈ d.table.toFinset, rowCost r

theorem item_le (w : Bits) : bill (row w) ≤ w.length := by
  have hk : sourceCost (origin (row w)) + keyCost (row w).1 ≤ 2*(undelimit w).length :=
    key_charge _
  unfold bill rowCost
  split
  next h =>
    have ha : 4 + movement (row w).2 + successor (row w).2 + overhead (row w).2 ≤
        (dropDelimited w).length := live_size _ h
    have := rest_cost w (by omega)
    omega
  next h =>
    rw [zero_add]
    exact (inactive_size _ h).trans (Turing.MultiTapeTM.length_dropDelimited_le _)

theorem aggregate_le (w : Bits) (ht : 0 < (decodeDesc (undelimit w)).tapes)
    (hr : 4 ≤ (decodeDesc (undelimit w)).table.length) :
    4*(∑ r ∈ (decodeDesc (undelimit w)).table.toFinset, bill r) + 14 ≤ w.length := by
  let y := dropDelimited (dropDelimited (undelimit w))
  have hh : (decodeDesc (undelimit w)).table = (frames y).map row := rfl
  have hs := list_sum bill (decodeDesc (undelimit w)).table
  rw [hh,List.map_map] at hs
  have he : ((frames y).map (bill ∘ row)).sum ≤ ((frames y).map List.length).sum :=
    List.sum_le_sum fun z _ => item_le z
  rw [hh]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (hs.trans he)) _).trans (headers w ht hr)

set_option exponentiation.threshold 500 in
theorem budget (h : Matches sat 4 i) (hi : i+1 < 2^493) (hd : ¬limited (descAt i))
    (hr : 4 ≤ (descAt i).table.length) :
    rows (descAt i) + 4*work (descAt i) ≤ 117 := by
  have hw : (Ladner.word i).length ≤ 492 := by
    by_contra! hn
    exact hi.not_ge ((Nat.pow_le_pow_right (by decide) hn).trans (Ladner.two_pow_length_word_le i))
  have ht : 0 < (descAt i).tapes := Nat.pos_of_ne_zero fun he => hd (.inl he)
  have h₁ : 4*(∑ r ∈ (descAt i).table.toFinset, bill r) + 14 ≤ (Ladner.word i).length :=
    aggregate_le _ ht hr
  obtain ⟨r,hr,he⟩ := occurs ((matched h (by simp : ([] : List Bool).length ≤ 4)).mpr nil_yes)
  have h₂ : 2 ≤ ∑ r ∈ (descAt i).table.toFinset, extra r.2 := by
    have h' := Finset.single_le_sum (f:=fun r : Entry => extra r.2) (fun _ _ => Nat.zero_le _)
      (List.mem_toFinset.mpr hr)
    rwa [extra,ite_eq_left he] at h'
  simp only [bill,overhead,sum_add_distrib,← Finset.mul_sum] at h₁
  unfold rows work
  omega

variable {a e u v z f : Entry} {s : Option ℕ} {b : ℕ}

def reserve (k : Key) := 4*k.state + workCost k.work - 6

theorem reserve_spec (ha : takes d s a) (hd : ¬limited d) :
    4*a.1.state ≤ reserve a.1 ∧
    (reserve a.1 < 2 → a.1.state = 0 ∧ a.1.work = [none] ∧ d.tapes = 1) := by
  have hn := ha.nonempty hd
  have hw := ha.2
  unfold reserve
  have ht : 6 ≤ workCost a.1.work := by
    unfold workCost; split <;> first | omega | contradiction
  refine ⟨by omega,fun h => ⟨by omega,?_⟩⟩
  have he : a.1.work = [none] := by
    unfold workCost at h
    split at h <;> first | assumption | omega | contradiction
  exact ⟨he,by rw [←hw,he];rfl⟩

theorem reserve_pair (ha : takes d s a) (he : takes d s e) (hd : ¬limited d)
    (hne : a.1 ≠ e.1) : 2 ≤ reserve a.1 + reserve e.1 := by
  by_contra! h
  obtain ⟨h₁,h₂,_⟩ := (reserve_spec ha hd).2 (by omega)
  obtain ⟨h₃,h₄,_⟩ := (reserve_spec he hd).2 (by omega)
  exact hne ((show ∀ x y : Key,
      x.state = y.state → x.input = y.input → x.work = y.work → x = y
      by rintro ⟨_,_,_⟩ ⟨_,_,_⟩;simp;tauto) _ _ (h₁.trans h₃.symm)
      (ha.1.2.1.trans he.1.2.1.symm) (h₂.trans h₄.symm))

theorem cost_eq (ha : takes d s a) (hd : ¬limited d) :
    rowCost a = 11 + reserve a.1 + keyCost a.1 + movement a.2 + successor a.2 := by
  rw [rowCost,ite_eq_left ha.1.2.2,origin,sourceCost,reserve]
  have : 6 ≤ workCost a.1.work := by
    have hn := ha.nonempty hd
    unfold workCost; split <;> first | omega | contradiction
  dsimp
  omega

theorem bit_eq (ha : takes d (some b) a) (hd : ¬limited d) :
    rowCost a = 15 + 4*b + reserve a.1 + movement a.2 + successor a.2 := by
  rw [cost_eq ha hd,keyCost,ha.1.2.1,symbolCost,ite_eq_right (ha.nonempty hd)]
  omega

theorem blank_eq (ha : takes d none a) (hd : ¬limited d) :
    rowCost a = 11 + reserve a.1 + movement a.2 + successor a.2 := by
  rw [cost_eq ha hd,keyCost,ha.1.2.1,symbolCost]
  omega

theorem pass_eq (ha : passes d b a) (hd : ¬limited d) :
    rowCost a = 17 + 4*b + reserve a.1 + successor a.2 := by
  rw [bit_eq ha.1 hd,movement,ha.2.1,ite_eq_right (by decide)]
  omega

/-- The contribution of a write is at least the previous charge even for
a move that also changes the current symbol. -/
theorem debit_le (e : Edit) : debit e ≤ cost e := by
  rcases e with ⟨_ | (_ | x),m⟩ <;> cases m <;>
    simp [debit,edit,Transit.bans,Transit.marks,cost,rate]

theorem total_le (hd : ¬limited d) :
    8 ≤ work d := by
  refine le_trans (all_ops hd) (sum_le_sum ?_)
  exact fun _ _ => List.sum_le_sum fun a _ => debit_le a

theorem other_row (h : ∃ u v, takes d s u ∧ takes d s v ∧ u.1 ≠ v.1) (a : Entry) :
    ∃ e, takes d s e ∧ a.1 ≠ e.1 := by
  obtain ⟨u,v,hu,hv,hne⟩ := h
  by_cases he : a.1 = u.1
  · exact ⟨v,hv,by rw [he]; exact hne⟩
  exact ⟨u,hu,he⟩

theorem four_rows (hx : takes d none u) (hy : takes d none v) (hne : u.1 ≠ v.1)
    (ha : takes d (some 1) a) (hz : takes d (some 0) z) :
    4 ≤ d.table.length ∧ rowCost u + rowCost v + rowCost a + rowCost z ≤ rows d := by
  have h₁ : u ≠ v := fun h => hne (congrArg Prod.fst h)
  have h₂ := hx.ne ha (by decide)
  have h₃ := hx.ne hz (by decide)
  have h₄ := hy.ne ha (by decide)
  have h₅ := hy.ne hz (by decide)
  have h₆ := ha.ne hz (by decide)
  have hs : ({u,v,a,z} : Finset Entry) ⊆ d.table.toFinset := by
    simp [Finset.subset_iff,hx.1.1,hy.1.1,ha.1.1,hz.1.1]
  have hc := (card_le_card hs).trans (List.toFinset_card_le _)
  have hw := sum_le_sum_of_subset_of_nonneg (f:=rowCost) hs (by intros;omega)
  simpa [h₁,h₂,h₃,h₄,h₅,h₆,rows,add_assoc] using And.intro hc hw

theorem fifth_row (hx : takes d none u) (hy : takes d none v) (hne : u.1 ≠ v.1)
    (ha : takes d (some 1) a) (hz : takes d (some 0) z)
    (he : takes d (some b) e) (hea : e.1 ≠ a.1) (hez : e.1 ≠ z.1) :
    rowCost e + rowCost u + rowCost v + rowCost a + rowCost z ≤ rows d := by
  have h₁ : u ≠ v := fun h => hne (congrArg Prod.fst h)
  have h₂ := hx.ne ha (by decide)
  have h₃ := hx.ne hz (by decide)
  have h₄ := hy.ne ha (by decide)
  have h₅ := hy.ne hz (by decide)
  have h₆ := ha.ne hz (by decide)
  have h₇ := he.ne hx (by simp)
  have h₈ := he.ne hy (by simp)
  have h₉ : e ≠ a := fun h => hea (congrArg Prod.fst h)
  have h₀ : e ≠ z := fun h => hez (congrArg Prod.fst h)
  have hs : ({e,u,v,a,z} : Finset Entry) ⊆ d.table.toFinset := by
    simp [Finset.subset_iff,hx.1.1,hy.1.1,ha.1.1,hz.1.1,he.1.1]
  have hw := sum_le_sum_of_subset_of_nonneg (f:=rowCost) hs (by intros;omega)
  simpa [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₀,rows,add_assoc] using hw

set_option exponentiation.threshold 500

theorem thirteen (h : Matches sat 4 i) (hi : i+1 < 2^493) (hd : ¬limited (descAt i))
    (hh : ∃ u v, takes (descAt i) none u ∧ takes (descAt i) none v ∧ u.1 ≠ v.1) :
    work (descAt i) ≤ 13 := by
  obtain ⟨u,v,hu,hv,huv⟩ := hh
  obtain ⟨z,hz⟩ := crossing h false
  obtain ⟨a,ha⟩ := crossing h true
  change passes (descAt i) 0 z at hz
  change passes (descAt i) 1 a at ha
  obtain ⟨hl,hs⟩ := four_rows hu hv huv ha.1 hz.1
  rw [blank_eq hu hd,blank_eq hv hd,pass_eq ha hd,pass_eq hz hd] at hs
  have := budget h hi hd hl
  have := reserve_pair hu hv hd huv
  omega

theorem nine (h : Matches sat 4 i) (hi : i+1 < 2^493) (hd : ¬limited (descAt i))
    (hh : ∃ u v, takes (descAt i) none u ∧ takes (descAt i) none v ∧ u.1 ≠ v.1)
    (hz : ∃ u v, takes (descAt i) (some 0) u ∧ takes (descAt i) (some 0) v ∧ u.1 ≠ v.1) :
    work (descAt i) ≤ 9 := by
  obtain ⟨u,v,hu,hv,huv⟩ := hh
  obtain ⟨z,hm⟩ := crossing h false
  obtain ⟨a,ha⟩ := crossing h true
  change passes (descAt i) 0 z at hm
  change passes (descAt i) 1 a at ha
  obtain ⟨e,he,hze⟩ := other_row hz z
  have hea : e.1 ≠ a.1 := fun h' => (by decide : some (0:ℕ) ≠ some 1)
    (he.1.2.1.symm.trans ((congrArg Key.input h').trans ha.1.1.2.1))
  have hs := fifth_row hu hv huv ha.1 hm.1 he hea (Ne.symm hze)
  rw [bit_eq he hd,blank_eq hu hd,blank_eq hv hd,pass_eq ha hd,pass_eq hm hd] at hs
  have := budget h hi hd (four_rows hu hv huv ha.1 hm.1).1
  have := reserve_pair hu hv hd huv
  have := reserve_pair hm.1 he hd hze
  omega

theorem compact_budget (h : Matches sat 4 i) (hi : i+1 < 2^493)
    (hd : ¬limited (descAt i))
    (ha : takes (descAt i) (some 1) a) (he : takes (descAt i) (some 1) e)
    (hae : a.1 ≠ e.1) (hz : passes (descAt i) 0 z)
    (hu : takes (descAt i) none u) (hv : takes (descAt i) none v) (huv : u.1 ≠ v.1) :
    reserve u.1 + reserve v.1 + reserve a.1 + reserve e.1 + reserve z.1 +
      movement u.2 + movement v.2 + movement a.2 + movement e.2 +
      successor a.2 + 4*work (descAt i) ≤ 40 := by
  have hez : e.1 ≠ z.1 := fun h' => (by decide : some (1:ℕ) ≠ some 0)
    (he.1.2.1.symm.trans ((congrArg Key.input h').trans hz.1.1.2.1))
  have hs := fifth_row hu hv huv ha hz.1 he (Ne.symm hae) hez
  rw [bit_eq he hd,blank_eq hu hd,blank_eq hv hd,bit_eq ha hd,pass_eq hz hd] at hs
  have := budget h hi hd (four_rows hu hv huv ha hz.1).1
  omega

theorem component_costs (hd : ¬limited d) (hw : work d ≤ 8) :
    (∑ r ∈ d.table.toFinset, spend .mark r.2) ≤ 4 ∧
    (∑ r ∈ d.table.toFinset, spend .left r.2) ≤ 2 ∧
    (∑ r ∈ d.table.toFinset, spend .right r.2) ≤ 2 := by
  have hs : ∑ r ∈ d.table.toFinset, total r.2 ≤ work d :=
    sum_le_sum fun _ _ => List.sum_le_sum fun a _ => debit_le a
  simp only [decompose,sum_add_distrib] at hs
  have h₁ := charge .mark hd
  have h₂ := charge .left hd
  have h₃ := charge .right hd
  simp only [rate] at h₁ h₂ h₃
  omega

end QGCT.TapePrice
