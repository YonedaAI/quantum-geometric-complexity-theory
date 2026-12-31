module

public import QGCT.Quantum.SatRouteTop

/-!
# Disjoint copies of a complete unit-clause table inside longer unit encodings
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Function
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.ElementDistinctness
open Cslib.Circuits.Frontier Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Quantum.SatRoute
open scoped Classical

namespace QGCT.Quantum.SatRobust

variable {d L M n : ℕ} {F : CNF ℕ}

open SatFlow (address address_inj address_size)

def width (d : ℕ) := 8*d+43

def label (u : BitString d) : CNF ℕ := [[(address u,true)]]

lemma one_length (u : BitString d) (s : Bool) :
    (encCNF [[(address u,s)]]).length = width d := by
  simp [encCNF,Encoding.encNat_apply,Nat.size_eq_bits_len,address_size,width]
  omega

lemma label_length (u : BitString d) :
    (encCNF (label u)).length = width d := one_length _ _

lemma concat (F G : CNF ℕ) : encCNF (F ++ G) = encCNF F ++ encCNF G :=
  encList_append _ _ _

lemma fresh (u : BitString d) (hf : Units F) (hm : (encCNF F).length < width d) :
    address u ∉ F.vars := by
  intro hh
  obtain ⟨c,hc,s,hs⟩ := CNF.mem_vars.mp hh
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp (hf _ hc)
  subst c
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨P,Q,hq⟩ := List.append_of_mem hc
  have he : F = P ++ ([[(address u,s)]] ++ Q) := hq
  rw [he,concat,concat,List.length_append,List.length_append,one_length] at hm
  omega

lemma label_units (u : BitString d) (hf : Units F) : Units (label u ++ F) := by
  intro c hc
  rcases List.mem_append.mp hc with hh|hh
  · rw [List.mem_singleton.mp hh]
    rfl
  exact hf c hh

lemma label_sat (u : BitString d) (hf : Units F) (hm : (encCNF F).length < width d) :
    label u ++ F ∈ SAT ↔ F ∈ SAT := by
  constructor
  · rintro ⟨τ,hτ⟩
    rw [CNF.eval_append,Bool.and_eq_true_iff] at hτ
    exact ⟨τ,hτ.2⟩
  rintro ⟨τ,hτ⟩
  let υ := update τ (address u) true
  have he : F.eval υ = F.eval τ := CNF.eval_congr fun i hi =>
    update_of_ne (by rintro rfl; exact fresh u hf hm hi) _ _
  refine ⟨υ,?_⟩
  rw [CNF.eval_append,he,hτ]
  simp [label,υ]

/-- For any two suffixes of the same short length, the sets of
occurring variables determine the label uniquely. -/
lemma label_support {u v : BitString d} {G : CNF ℕ} (hg : Units G)
    (hm : (encCNF G).length < width d)
    (hs : ∀ i ∈ (label u ++ F).vars, i ∈ (label v ++ G).vars) : u = v := by
  have h := hs (address u) (CNF.mem_vars.mpr
    ⟨[(address u,true)],by simp [label],true,List.mem_singleton_self _⟩)
  rw [CNF.mem_vars] at h
  obtain ⟨c,hc,s,hi⟩ := h
  rcases List.mem_append.mp hc with hh|hh
  · rw [List.mem_singleton.mp hh] at hi
    exact address_inj (Prod.mk.inj (List.mem_singleton.mp hi)).1
  exact (fresh u hg hm (CNF.mem_vars.mpr ⟨c,hh,s,hi⟩)).elim

lemma prefix_pins (u : BitString d) (hL : L = width d + M) :
    ∃ e : Fin M ↪ Fin L, ∃ pad : BitString L, ∀ x : BitString M,
      List.ofFn (extend e x pad) = encCNF (label u) ++ List.ofFn x := by
  have he : L = (encCNF (label u)).length + M := (label_length u ▸ hL)
  clear hL
  subst L
  let v := (encCNF (label u)).get
  let e : Fin M ↪ Fin ((encCNF (label u)).length + M) := Fin.natAddEmb _
  let pad := Fin.append v (fun _ : Fin M => false)
  refine ⟨e,pad,fun x => ?_⟩
  have hh : extend e x pad = Fin.append v x := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [extend_apply',Fin.append_left]
      · exact Fin.append_left _ _ _
      rintro ⟨a,ha⟩
      exact Fin.castAdd_ne_natAdd _ _ ha.symm
    intro j
    rw [Fin.append_right]
    exact e.injective.extend_apply _ _ j
  rw [hh,List.ofFn_fin_append]
  exact congrArg (fun l => l ++ List.ofFn x) (List.ofFn_get _)

/-- A canonical unit encoding with the specified first unit. All
suffixes are allowed and may themselves repeat arbitrary units. -/
def Block (u : BitString d) (x : BitString L) :=
  ∃ F, List.ofFn x = encCNF (label u ++ F) ∧ Units F

lemma Block.valid {u : BitString d} {x : BitString L} (h : Block u x) : Valid x := by
  obtain ⟨F,hF,hU⟩ := h
  exact ⟨_,hF,label_units _ hU⟩

lemma exact_sat {x : BitString L} (he : List.ofFn x = encCNF F) :
    Prefix.sat.language.slice L x = true ↔ F ∈ SAT := by
  rw [Language.slice_eq_true_iff,he,Prefix.sat_language]
  change cnfDecoder.decode (encCNF F) ∈ SAT ↔ _
  rw [cnfDecoder.decode_enc]

theorem restrictions (u : BitString d) (hL : L = width d + M) (hm : M < width d) :
    ∃ e : Fin M ↪ Fin L, ∃ pad : BitString L, ∀ x : BitString M, Valid x →
      Block u (extend e x pad) ∧
        Prefix.sat.language.slice L (extend e x pad) = Prefix.sat.language.slice M x := by
  obtain ⟨e,p,hp⟩ := prefix_pins u hL
  refine ⟨e,p,?_⟩
  rintro x ⟨F,he,hf⟩
  have hh : List.ofFn (extend e x p) = encCNF (label u ++ F) := by rw [hp,he,concat]
  refine ⟨⟨F,hh,hf⟩,?_⟩
  rw [Bool.eq_iff_iff,exact_sat hh,exact_sat he,label_sat _ hf]
  rwa [← he,List.length_ofFn]

def support (x : BitString L) : Set ℕ :=
  {i | i ∈ (cnfDecoder.decode (List.ofFn x)).vars}

lemma Block.incomparable {u v : BitString d} {x y : BitString L}
    (hx : Block u x) (hy : Block v y) (hL : L = width d + M) (hm : M < width d)
    (hs : support x ⊆ support y) : u = v := by
  obtain ⟨F,hf,_⟩ := hx
  obtain ⟨G,hg,hu⟩ := hy
  have hh : (encCNF G).length = M := by
    have he := congrArg List.length hg
    rw [List.length_ofFn,concat,List.length_append,label_length] at he
    omega
  refine label_support (F:=F) hu (hh.trans_lt hm) ?_
  simp only [support,hf,hg,cnfDecoder.decode_enc] at hs
  exact hs

lemma Block.disjoint {u v : BitString d} {x : BitString L}
    (hx : Block u x) (hy : Block v x) : u = v := by
  obtain ⟨F,hf,_⟩ := hx
  obtain ⟨G,hg,_⟩ := hy
  have he := encCNF.injective (hf.symm.trans hg)
  exact address_inj (Prod.mk.inj (List.singleton_inj.mp (List.cons.inj he).1)).1

end QGCT.Quantum.SatRobust
