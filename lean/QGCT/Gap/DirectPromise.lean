module

public import QGCT.Gap.DirectStable

/-!
# Ten binary gates on the favored promise

No assignment of values to the omitted rejected rows
can lower the one-block bound. Every gate can use
arbitrary signs on both inputs and on its output.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {f x y z : Wire 7} {l i j : Vertex} {D : Row → Prop} {P : Scheme D}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem distinguishing_probes : ∀ i ∈ selectors, ∀ j : Vertex, j ∉ selectors →
    ∃ a k : Vertex, k ∈ selectors ∧ required (line a j) ∧ required (line a k) ∧
    seven (line a j) = false ∧ seven (line a k) = false ∧
    seven (line a i) = true ∧ seven (raise (line a j) i) = true ∧
    seven (raise (line a j) k) = true := by decide

theorem promise_distinguish (hf : Fits seven (Favored l) f)
    (hi : Select oneBlock i) (hj : ¬ Select oneBlock j) :
    ∃ s t : Row, ∃ k, Select oneBlock k ∧ (∀ a, s a ≠ t a → a = j) ∧
      f s ≠ f (raise s i) ∧ f t ≠ f (raise t i) ∧ f (raise s k) ≠ f (raise t k) := by
  obtain ⟨a,k,hk,hj',hk',ha,hb,hc,hd,he⟩ :=
    distinguishing_probes i (select_one.mp hi) j (mt select_one.mpr hj)
  refine ⟨point a,line a j,k,select_one.mpr hk,?_,?_,?_,?_⟩
  · rw [← raise_point]; exact raise_only _ _
  · rw [raise_point,hf.reject _ (favored_point l a),hf.accept _ hc]
    decide
  · rw [hf.on_required hj',ha,hf.accept _ hd]; decide
  rw [raise_point,hf.on_required hk',hb,hf.accept _ he]
  decide

theorem Blind.promise_pass (hb : Blind oneBlock x) (hi : Select oneBlock i)
    (ht : P.Trimmed f) (hz : P.Unique (source i) z)
    {β : Bool} (hk : ∀ s t, x s = β → x t = β → z s = z t)
    {s : Row} (hs : f s ≠ f (raise s i)) :
    x s ≠ β := by
  intro h
  have he := hb i hi s _ (raise_only s i)
  have hc := (Net.Corridor.beginAt P (mem_base.mpr ⟨i,rfl⟩)).step hz
  exact hc.root ht (changes (raise_only s i)) hs (hk _ _ h (he.symm.trans h))

theorem Blind.promise_outside (hf : Fits seven (Favored l) f) (hl : l ∈ selectors)
    (hb : Blind oneBlock x) (hi : Select oneBlock i)
    (ht : P.Trimmed f) (hz : P.Unique (source i) z)
    (hx : x ∈ P.args z) : x ∈ P.exterior := by
  have hn : ¬ P.Reached x := by
    rintro ⟨w,hw,⟨hc⟩⟩
    obtain ⟨j,rfl⟩ := mem_base.mp hw
    have hj : ¬ Select oneBlock j := by
      intro he
      obtain ⟨s,t,hs,hd⟩ := hf.all_inputs hl j
      exact hc.root ht (changes hd) hs (hb _ he _ _ hd)
    obtain ⟨s,t,l,hl,hd,hs,hu,hm⟩ := promise_distinguish hf hi hj
    obtain ⟨β,hk⟩ := stops hz.gate hx
    have ha := hb.promise_pass hi ht hz hk hs
    have he := hb.promise_pass hi ht hz hk hu
    have hh : x s = x t := by revert ha he; cases x s <;> cases x t <;> cases β <;> simp
    have hw (a) (h : raise s l a ≠ raise t l a) : a = j :=
      hd a (fun he => h (by simp [raise,he]))
    exact hc.root ht (changes hw) hm
      ((hb l hl s _ (raise_only _ _)).symm.trans (hh.trans (hb l hl t _ (raise_only _ _))))
  exact Net.mem_exterior.mpr ⟨(P.mem_all.mp (P.source hz.gate hx)).resolve_left
    (fun hi => hn (P.reached_primary hi)),hn⟩


theorem promise_standby (hf : Fits seven (Favored l) f) (hl : l ∈ selectors)
    (ht : OneTight P f) (hx : x ∈ P.exterior) (s : Row) : x (standby oneBlock s) = x s := by
  apply same (Net.mem_exterior.mp hx).1
  intro w hw
  obtain ⟨hu,hq⟩ := ht.exterior_input hx hw
  obtain ⟨j,rfl⟩ := mem_base.mp (ht.guarded.subset hu)
  exact standby_preserves hu (fun hj => private_selector hf hl hj ht hq) s

theorem promise_essential (hf : Fits seven (Favored l) f) (hi : Select oneBlock i) (s : Row) :
    f (standby oneBlock s) ≠ f (raise (standby oneBlock s) i) := by
  have hh : thin (standby oneBlock s) := by
    left
    simp [standby,oneBlock,selectors]
  have hd : seven (standby oneBlock s) = false := by simp [seven_apply,standby,oneBlock,selectors]
  have he : seven (raise (standby oneBlock s) i) = true :=
    edge_on 6 i (center_edge i (select_one.mp hi)) _ (by simp [raise,standby,oneBlock])
      (by simp [raise])
  rw [hf.reject _ (thin_favored hh hd l),hf.accept _ he]
  decide

theorem promise_not_tight (hf : Fits seven (Favored l) f) (hl : l ∈ selectors) :
    ¬ OneTight P f := by
  intro ht
  obtain ⟨i,z,x,hi,hz,hx,hb⟩ := first_promise hf hl ht
  have he := hb.promise_outside hf hl hi ht.used.toTrimmed hz hx
  obtain ⟨β,hk⟩ := stops hz.gate hx
  obtain ⟨s,hs⟩ := exterior_flexible ht (hf.robust hl) he β
  exact hb.promise_pass hi ht.used.toTrimmed hz hk (promise_essential hf hi s)
    ((promise_standby hf hl ht he s).trans hs)

theorem promise_lower : PromiseLower := by
  intro l hl g hg P ht
  have hp : P.Protected (robustSet oneBlock) :=
    protected_inputs (H:=core oneBlock) ht
      (fun _ hi => hg.robust hl _ (mem_image.mpr ⟨_,hi,rfl⟩))
  by_contra! hh
  apply promise_not_tight (P:=P) hg hl
  refine ⟨hp,used ht (hg.all_inputs hl) hg.not_base,hg.not_base,?_⟩
  rw [base_card,robust_card,Fintype.card_unit]
  omega

end QGCT.Gap.PairTests
