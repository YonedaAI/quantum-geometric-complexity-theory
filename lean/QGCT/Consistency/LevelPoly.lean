module

public import QGCT.Consistency.FiniteLevel

/-!
# A nonvacuous polynomial calibration through each fixed degree

The degree cap is fixed before taking a polynomial language.
All mixed inputs at or below that cap have correct answers.
The resulting candidate is stable on every exact ternary input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Faces

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

open Cslib.Complexity.UniformDiagonalization QGCT.Consistency.Benchmark

variable {A B C : Clause ℕ} {φ ψ ρ s t : Formula} {u v w : Term} {τ : ℕ → Bool}


theorem zero_level : level 0 = Width.reference := by
  ext x
  rw [Width.reference_eq]
  change (within 0 (formula x) ∧ _) ↔ _
  apply and_congr_left
  intro _
  constructor
  · intro hh C hc
    by_contra! hn
    have hh' : high (formula x) = [] := by simpa using hh.2
    have := high_iff.mpr ⟨hc,hn⟩
    rw [hh'] at this
    exact List.not_mem_nil this
  intro hb
  have he : low (formula x) = formula x :=
    List.filter_eq_self.mpr fun C hc => decide_eq_true (hb _ hc)
  refine ⟨narrow_iff.mpr (fun _ hc => (hb _ hc).trans (by decide)),?_⟩
  rw [← he,high_low]
  exact le_rfl

theorem level_step (k : ℕ) (x : Word) :
    x ∈ level (k+1) ↔ narrow (formula x) = true ∧
      (encCNF (left (formula x)) ∈ level k ∨ encCNF (right (formula x)) ∈ level k) := by
  by_cases h : narrow (formula x) = true
  swap
  · simp [level,within,h]
  have hh : x ∈ Prefix.sat.language ↔ encCNF (formula x) ∈ Prefix.sat.language := by
    rw [semantics,semantics,decode]
  change (within (k+1) (formula x) ∧ x ∈ Prefix.sat.language) ↔ _
  rw [hh,split h]
  obtain ⟨hl,hr⟩ := shapes (k := k) h
  simp only [level,Set.mem_ofPred_eq,decode,hl,hr,h,true_and]
  unfold within
  rw [and_iff_right h,and_or_left]

theorem level_poly (k : ℕ) : level k ∈ P encBits := by
  induction k with
  | zero => rw [zero_level]; exact Width.reference_poly
  | succ k ih =>
    obtain ⟨f,hf,he⟩ := ih
    have h : ComputableInPolyTime formula encBits encCNF := by unfold formula; fun_prop
    have hl := hf.comp (first_poly.comp h).encoding_comp
    have hr := hf.comp (second_poly.comp h).encoding_comp
    refine ⟨_,(narrow_poly.comp h).bool_and' (hl.bool_or' hr),?_⟩
    intro x
    simp only [level_step,Function.comp_apply,Bool.and_eq_true,Bool.or_eq_true,he]

def capped (k : ℕ) : Set Word := baseline ∪ level k

theorem capped_poly (k : ℕ) : capped k ∈ P encBits := by
  obtain ⟨f,hf,he⟩ := baseline_poly
  obtain ⟨g,hg,he'⟩ := level_poly k
  refine ⟨_,hf.bool_or' hg,?_⟩
  intro x
  simp [capped,he,he']

theorem capped_bracket (k : ℕ) : Bracket (capped k) :=
  ⟨Set.subset_union_left,fun _ hx => hx.elim (sound _) (fun h => h.2)⟩

theorem Mixed.small (h : Mixed n φ) : narrow φ = true :=
  narrow_iff.mpr (fun _ hc => (h _ hc).2.1)

theorem Mixed.many (h : Mixed n φ) : (high φ).length = degree φ := by
  induction φ with
  | nil => rfl
  | cons C φ ih =>
    have ht := ih h.tail
    obtain ⟨hl,hu,_⟩ := h.head
    by_cases he : C.length ≤ 2
    · simp [high,degree,he] at ht ⊢
      omega
    simp [high,degree,he] at ht ⊢
    omega

theorem covered (h : Mixed n φ) (hd : degree φ ≤ k) :
    Right (capped k) (encCNF φ) := by
  refine ⟨(capped_bracket k).2 _,fun hx => Or.inr ⟨?_,hx⟩⟩
  rw [decode]
  exact ⟨h.small,h.many.trans_le hd⟩

theorem exact_level (h : Width.Regular n 3 φ) (k : ℕ) :
    encCNF φ ∈ level k ↔ φ.length ≤ k ∧ encCNF φ ∈ Prefix.sat.language := by
  have hv : high φ = φ :=
    List.filter_eq_self.mpr fun C hc => by simp [(h _ hc).1]
  change (within k (formula (encCNF φ)) ∧ _) ↔ _
  rw [decode,within,hv,and_iff_right (Mixed.of_three h).small]

theorem capped_stable (k n : ℕ) : Stable (capped k) n := by
  intro s t u v w h
  have hh := rotate h
  simp only [capped,Set.mem_union,exact_level h,exact_level hh,List.length_append,List.length_cons]
  exact or_congr (baseline_stable _ _ _ _ _ _ h) (and_congr Iff.rfl (sat_stable _ _ _ _ _ _ h))

/-- Calibration on every raw word decoding to a formula of width at most
three with at most k ternary clauses. No variable or ordering promise. -/
def CorrectThrough (F : Set Word) (k : ℕ) :=
  ∀ x, within k (formula x) → Right F x

theorem capped_through (k : ℕ) : CorrectThrough (capped k) k :=
  fun _ h => ⟨(capped_bracket k).2 _,fun hx => Or.inr ⟨h,hx⟩⟩

theorem within.shorten (h : within k (s ++ C::t)) (he : B.length < C.length) :
    within k (s ++ B::t) := by
  have hc := narrow_iff.mp h.1
  have hh : C.length ≤ 3 := hc C (by simp)
  constructor
  · apply narrow_iff.mpr
    intro A hA
    rcases List.mem_append.mp hA with hs|ht
    · exact hc _ (List.mem_append_left _ hs)
    rcases List.mem_cons.mp ht with rfl|ht
    · omega
    exact hc _ (List.mem_append_right _ (List.mem_cons_of_mem _ ht))
  have hb : B.length ≤ 2 := by omega
  have hm := h.2
  by_cases hu : C.length ≤ 2 <;>
    simp [high,List.filter_append,hu,hb] at hm ⊢ <;> omega

theorem within.next (h : within k (formula x)) (hs : Deletion.Split x y z) :
    within k (formula y) ∧ within k (formula z) := by
  obtain ⟨_,_,s,t,u,v,w,hx,hy,hz⟩ := hs
  rw [hx] at h
  rw [hy,hz]
  exact ⟨h.shorten (by simp),h.shorten (by simp)⟩

theorem CorrectThrough.passes (h : CorrectThrough F k) (hx : within k (formula x)) :
    Local F x := by
  constructor
  · exact fun ht => (h _ hx).trans ht.correct
  intro y z hs
  obtain ⟨hy,hz⟩ := hx.next hs
  exact (h _ hx).trans (hs.correct.trans (or_congr (h _ hy).symm (h _ hz).symm))

theorem CorrectThrough.on_mixed (h : CorrectThrough F k) (hp : Mixed n φ)
    (hd : degree φ ≤ k) : Local F (encCNF φ) := by
  apply h.passes
  rw [decode]
  exact ⟨hp.small,hp.many.trans_le hd⟩

theorem CorrectThrough.calibrated (h : CorrectThrough F k) : Width.Calibrated F := by
  intro x hx
  apply h
  have he : low (formula x) = formula x :=
    List.filter_eq_self.mpr fun _ hc => decide_eq_true (hx _ hc)
  refine ⟨narrow_iff.mpr (fun _ hc => (hx _ hc).trans (by decide)),?_⟩
  rw [← he,high_low]
  exact Nat.zero_le _

variable {i : ℕ} {S : Finset Formula}

theorem Surrounded.large (H : Surrounded i n φ S)
    (hc : CorrectThrough (Uniform.Search.base i) k) : k < degree φ := by
  by_contra! hd
  have hlo := hc.on_mixed H.mixed hd
  obtain ⟨s,t,u,v,w,rfl⟩ := H.mixed.has_three H.ternary
  obtain ⟨_,hs,he⟩ := H.fails s t u v w rfl
  exact (conflict_iff (fun x => pIndexed (i,x)) _ _ _).mp he |>.elim
    (fun h => h.2.2.2 (hlo.1 h.2.2.1)) (fun h => h.2 (hlo.2 _ _ hs))

theorem threshold_iff : YonedaAI.UniformGoal ↔
    ∀ k i, Bracket (Uniform.Search.base i) → (∀ n, Stable (Uniform.Search.base i) n) →
      CorrectThrough (Uniform.Search.base i) k →
        ∀ j, ∃ n > j, ∃ φ S, k < degree φ ∧ Consensus i n φ S := by
  constructor
  · intro hg k i hi hs hc j
    obtain ⟨n,hn,φ,S,H⟩ := stable_iff.mp hg i hi hs j
    exact ⟨n,hn,φ,S,H.large hc,H⟩
  intro h
  rw [uniform_sat]
  intro hp
  obtain ⟨i,he⟩ := Uniform.Search.exhaustive hp
  obtain ⟨_,_,_,_,_,H⟩ := h 0 i (he.symm ▸ Benchmark.upper)
    (by rw [he]; exact sat_stable) (by rw [he]; exact fun _ _ => Iff.rfl) 0
  exact H.wrong he


theorem exact_degree (h : Width.Regular n 3 φ) : degree φ = φ.length := by
  have hv : high φ = φ :=
    List.filter_eq_self.mpr fun C hc => by simp [(h _ hc).1]
  rw [← (Mixed.of_three h).many,hv]

theorem earliest (h : Width.Regular n 3 φ) (he : φ.length = k+1)
    (hk : Key τ φ) (hd : CNF.eval Fragment.dark φ = false) :
    Missing (capped k) n φ τ := by
  have hm := Mixed.of_three h
  have hdg := (exact_degree h).trans he
  refine ⟨hm,hk,?_,?_⟩
  · rintro (hh|hh)
    · obtain ⟨s,t,u,v,w,rfl⟩ := hm.has_three (by omega)
      exact Bool.false_ne_true (hd.symm.trans ((regular_baseline h).mp hh))
    have := ((exact_level h k).mp hh).1
    omega
  intro ψ ht hn hv
  have hw := ht.shorter hm hn
  exact (covered (ht.properties hm).1 (k := k) (by omega)).mpr (hk.eq hv).sat


theorem within.parent (h : Width.Regular n 3 (s ++ C::t))
    (hl : (s ++ C::t).length = k+1) (hb : B.length = 2) :
    within k (s ++ B::t) := by
  have hs (A) (ha : A ∈ s) := (h A (List.mem_append_left _ ha)).1
  have ht (A) (ha : A ∈ t) :=
    (h A (List.mem_append_right _ (List.mem_cons_of_mem _ ha))).1
  have he : high s = s := List.filter_eq_self.mpr fun A ha => by simp [hs A ha]
  have hv : high t = t := List.filter_eq_self.mpr fun A ha => by simp [ht A ha]
  constructor
  · apply narrow_iff.mpr
    intro A ha
    rcases List.mem_append.mp ha with hh|hh
    · exact (hs A hh).le
    rcases List.mem_cons.mp hh with rfl|hh
    · omega
    exact (ht A hh).le
  simp only [List.length_append,List.length_cons] at hl
  unfold high at he hv ⊢
  simp [List.filter_append,he,hv,hb]
  omega

theorem CorrectThrough.children (hc : CorrectThrough F k)
    (h : Width.Regular n 3 (formula x)) (hl : (formula x).length = k+1)
    (hs : Deletion.Split x y z) : Right F y ∧ Right F z := by
  obtain ⟨_,_,s,t,u,v,w,hx,hy,hz⟩ := hs
  rw [hx] at h hl
  have hh := (h (u::v::w) (by simp)).1
  simp only [List.length_cons] at hh
  constructor <;> apply hc
  · rw [hy]; exact within.parent h hl (by simp; omega)
  rw [hz]; exact within.parent h hl (by simp; omega)

theorem CorrectThrough.boundary (hc : CorrectThrough F k)
    (h : Width.Regular n 3 (formula x)) (hl : (formula x).length = k+1) :
    Local F x ↔ Right F x := by
  have bridge {y z} (hs : Deletion.Split x y z) :
      (x ∈ F ↔ y ∈ F ∨ z ∈ F) ↔ Right F x := by
    obtain ⟨hy,hz⟩ := hc.children h hl hs
    unfold Right at hy hz
    rw [hy,hz,← hs.correct]
    rfl
  constructor
  · intro hlo
    by_cases ht : Thin x
    · exact (hlo.1 ht).trans ht.correct.symm
    obtain ⟨y,z,hs⟩ := split_exists ht
    exact (bridge hs).mp (hlo.2 _ _ hs)
  exact fun hr => ⟨fun ht => hr.trans ht.correct,fun _ _ hs => (bridge hs).mpr hr⟩


end QGCT.Consistency.Faces
