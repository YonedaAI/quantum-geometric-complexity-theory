module

public import QGCT.Consistency.Anchors

/-!
# Disjoint conflicts for all finite addresses

The fresh-name version changes actual variable identifiers on fully
canonical formulas. The spelling version only changes raw words. For
unequal addresses no observation word is shared, even when one
address is longer than the other. A finite edit set of size less than
the number of addresses leaves a conflict wholly untouched.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Anchor

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

open Cslib.Complexity.UniformDiagonalization

variable {r s t u v w : Word} {a : Term} {i c N : ℕ}

variable {φ ψ ρ A B : Formula} {C D : Clause ℕ}


variable {R : Word → Formula → Word} {b₀ stride : ℕ}

/-- The same three bodies are used for every address. -/
structure Family (F : Set Word) (N n : ℕ) (R : Word → Formula → Word)
    (b₀ stride : ℕ) (φ ψ ρ : Formula) : Prop where
  seed : Seed (fixed F N) n φ ψ ρ
  fails : ∀ z, Fails F (R z φ) (R z ψ) (R z ρ)
  length : ∀ z A, (R z A).length = b₀ + stride*z.length + (encCNF (extra N ++ A)).length
  active : ∀ z A, Duplicate.Active (N+1+A.length) (R z A)
  apart : ∀ u v : Word, u ≠ v → ∀ A B, R u A ≠ R v B

theorem Seed.plain_family (H : Seed (fixed F N) n φ ψ ρ) (hf : Fresh F) :
    Family F N n (plain N n) (8*n+19) 8 φ ψ ρ :=
  ⟨H,H.canonical hf,plain_size N n,fun _ _ => tag_active _ _ _ _,
    fun _ _ he A B => mt (congrArg formula) (plain_separates N n he A B)⟩

theorem Seed.raw_family (H : Seed (fixed F N) n φ ψ ρ) (hf : Decoded F) :
    Family F N n (raw N) 11 4 φ ψ ρ :=
  ⟨H,H.opaque hf,raw_size N,fun _ _ => tag_active _ _ _ _,
    fun _ _ he => raw_separates N he⟩

theorem Family.indexed (H : Family (Uniform.Search.base i) N n R b₀ stride φ ψ ρ) (z : Word) :
    conflict (R z φ) (R z ψ) (R z ρ)
      (pIndexed (i,R z φ)) (pIndexed (i,R z ψ)) (pIndexed (i,R z ρ)) = true :=
  (conflict_iff (fun w => pIndexed (i,w)) _ _ _).mpr (H.fails z)

theorem Family.population (H : Family F N n R b₀ stride φ ψ ρ) (d : ℕ) :
    2^d ≤ (Duplicate.layer F (N+1+φ.length)
      (b₀ + stride*d + (encCNF (extra N ++ φ)).length)).card := by
  have hc : (univ : Finset (BitString d)).card = 2^d := by simp [BitString]
  rw [← hc]
  apply card_le_card_of_injOn (fun z => R (List.ofFn z) φ)
  · intro z _
    exact Duplicate.mem_layer.mpr ⟨by rw [H.length,List.length_ofFn],
      H.active _ _,(H.fails _).detect⟩
  intro u _ v _ he
  exact List.ofFn_injective (of_not_not fun hn => H.apart _ _ hn _ _ he)

theorem Family.free (H : Family F N n R b₀ stride φ ψ ρ) (E : Finset Word) (he : E.card < 2^d) :
    ∃ z : Word, z.length = d ∧ ∀ A, R z A ∉ E := by
  by_contra! hn
  have he' (i : BitString d) : ∃ e : E, ∃ A, R (List.ofFn i) A = e.val := by
    obtain ⟨A,hA⟩ := hn (List.ofFn i) List.length_ofFn
    exact ⟨⟨_,hA⟩,A,rfl⟩
  choose e A hh using he'
  have hi : Function.Injective e := by
    intro i j h
    by_contra hne
    exact H.apart (List.ofFn i) (List.ofFn j) (fun he => hne (List.ofFn_injective he)) (A i) (A j)
      ((hh i).trans ((congrArg Subtype.val h).trans (hh j).symm))
  exact he.not_ge (by simpa [BitString] using Fintype.card_le_of_injective e hi)

theorem Family.survives (H : Family F N n R b₀ stride φ ψ ρ)
    (E : Finset Word) (he : E.card < 2^d) :
    ∃ z : Word, z.length = d ∧ R z φ ∉ E ∧ R z ψ ∉ E ∧ R z ρ ∉ E ∧
      ∀ G, Edits F G E (b₀ + stride*d + (encCNF (extra N ++ φ)).length) →
        Fails G (R z φ) (R z ψ) (R z ρ) := by
  obtain ⟨z,hz,hz'⟩ := H.free E he
  refine ⟨z,hz,hz' _,hz' _,hz' _,?_⟩
  intro G hed
  rw [← hz,← H.length] at hed
  have hf := H.fails z
  exact hf.congr (hed _ le_rfl (hz' _)) (hed _ hf.lengths.1 (hz' _))
    (hed _ hf.lengths.2 (hz' _))

theorem Family.wrong (H : Family F N n R b₀ stride φ ψ ρ) : F ≠ Prefix.sat.language := by
  intro he
  have hh := H.fails []
  rw [he] at hh
  exact detects.mp hh.detect (correct _)

theorem canonical_iff : YonedaAI.UniformGoal ↔
    ∀ i, Fresh (Uniform.Search.base i) → ∀ N, ∃ n φ ψ ρ,
      Family (Uniform.Search.base i) N n (plain N n) (8*n+19) 8 φ ψ ρ := by
  constructor
  · intro hg i hf N
    obtain ⟨n,φ,ψ,ρ,H⟩ := exists_seed hg (Uniform.Search.base_poly i) N
    exact ⟨_,_,_,_,H.plain_family hf⟩
  intro h
  rw [uniform_sat]
  intro hp
  obtain ⟨i,hi⟩ := Uniform.Search.exhaustive hp
  obtain ⟨_,_,_,_,H⟩ := h i (by rw [hi]; exact sat_fresh) 0
  exact H.wrong hi

theorem raw_iff : YonedaAI.UniformGoal ↔
    ∀ i, Decoded (Uniform.Search.base i) → ∀ N, ∃ n φ ψ ρ,
      Family (Uniform.Search.base i) N n (raw N) 11 4 φ ψ ρ := by
  constructor
  · intro hg i hf N
    obtain ⟨n,φ,ψ,ρ,H⟩ := exists_seed hg (Uniform.Search.base_poly i) N
    exact ⟨_,_,_,_,H.raw_family hf⟩
  intro h
  rw [uniform_sat]
  intro hp
  obtain ⟨i,hi⟩ := Uniform.Search.exhaustive hp
  obtain ⟨_,_,_,_,H⟩ := h i (by rw [hi]; exact sat_decoded) 0
  exact H.wrong hi

/-- On a single positive leading unit using an otherwise absent
variable, remove that clause. Preserve every other decoded formula. -/
def redundant (φ : Formula) :=
  (φ.take 1).any fun C => decide (C.length = 1) &&
    C.any fun a => a.2 && !((CNF.vars (φ.drop 1)).any fun v => decide (v = a.1))

def shorten (φ : Formula) := if redundant φ then φ.drop 1 else φ

def normal (x : Word) := encCNF (shorten (formula x))

def normalized (F : Set Word) : Set Word := normal ⁻¹' F

theorem redundant_iff (φ : Formula) :
    redundant φ = true ↔ ∃ (a : ℕ) (ψ : Formula), φ = [(a,true)]::ψ ∧ a ∉ ψ.vars := by
  cases φ with
  | nil => simp [redundant]
  | cons C φ =>
    cases C with
    | nil => simp [redundant]
    | cons a C =>
      cases C with
      | nil =>
        obtain ⟨a,b⟩ := a
        cases b <;> simp [redundant]
        exact ⟨fun h hx => h _ hx rfl,fun h x hx he => h (he ▸ hx)⟩
      | cons b C => simp [redundant]

theorem normal_poly : ComputableInPolyTime normal encBits encBits := by
  have hr : ComputableInPolyTime redundant encCNF encBool := by fun_prop [redundant]
  have hs : ComputableInPolyTime shorten encCNF encCNF := by fun_prop [shorten]
  have hf : ComputableInPolyTime formula encBits encCNF := by unfold formula; fun_prop
  exact (hs.comp hf).encoding_comp

theorem normalized_poly (hp : F ∈ P encBits) : normalized F ∈ P encBits := by
  obtain ⟨f,hf,he⟩ := hp
  exact ⟨_,hf.comp normal_poly,fun x => he _⟩

theorem normal_unit (ha : b ∉ φ.vars) :
    normal (encCNF ([(b,true)]::φ)) = encCNF φ := by
  rw [normal,decode,shorten,ite_eq_left ((redundant_iff _).mpr ⟨b,φ,rfl,ha⟩)]
  rfl

theorem normalized_fresh (F : Set Word) : Fresh (normalized F) := by
  intro φ a b ha hb
  simp only [normalized,Set.mem_preimage,normal_unit ha,normal_unit hb]

theorem normalized_decoded (F : Set Word) : Decoded (normalized F) := by
  intro x y he
  simp only [normalized,Set.mem_preimage,normal,he]

theorem fixed_point : normalized Prefix.sat.language = Prefix.sat.language := by
  ext x
  change (normal x ∈ Prefix.sat.language ↔ x ∈ Prefix.sat.language)
  have he : encCNF (formula x) ∈ Prefix.sat.language ↔ x ∈ Prefix.sat.language :=
    sat_decoded _ _ (decode _)
  refine Iff.trans ?_ he
  rw [normal,shorten]
  split
  · next h =>
      obtain ⟨a,ψ,hψ,ha⟩ := (redundant_iff _).mp h
      rw [hψ]
      exact (prefix_sat a ha).symm
  rfl

/-- Both families use the same indexed polynomial candidate and the
same three bodies. Normalization removes the added fresh unit before
the underlying program sees the query. -/
theorem normalized_iff : YonedaAI.UniformGoal ↔
    ∀ i j, ∃ k ≥ j, Uniform.Search.base k = normalized (Uniform.Search.base i) ∧
      ∀ N, ∃ n φ ψ ρ,
        Family (Uniform.Search.base k) N n (plain N n) (8*n+19) 8 φ ψ ρ ∧
        Family (Uniform.Search.base k) N n (raw N) 11 4 φ ψ ρ := by
  constructor
  · intro h i j
    obtain ⟨k,hk,he⟩ := exists_setOf_pIndexed_eq
      (normalized_poly (Uniform.Search.base_poly i)) j
    have he : Uniform.Search.base k = normalized (Uniform.Search.base i) := he
    refine ⟨k,hk,he,fun N => ?_⟩
    obtain ⟨n,φ,ψ,ρ,H⟩ := exists_seed h (Uniform.Search.base_poly k) N
    exact ⟨_,_,_,_,H.plain_family (by rw [he]; exact normalized_fresh _),
      H.raw_family (by rw [he]; exact normalized_decoded _)⟩
  intro h
  rw [uniform_sat]
  intro hp
  obtain ⟨i,hi⟩ := Uniform.Search.exhaustive hp
  obtain ⟨k,_,he,hh⟩ := h i 0
  obtain ⟨_,_,_,_,H,_⟩ := hh 0
  exact H.wrong (he.trans (by rw [hi]; exact fixed_point))

theorem Seed.original_queries (H : Seed (fixed F N) n φ ψ ρ) (z : Word)
    (ha : Body n A) :
    normal (plain N n z A) = encCNF (extra N ++ A) ∧
      normal (raw N z A) = encCNF (extra N ++ A) := by
  constructor
  · rw [canonical_plain]
    exact normal_unit (skip_name _ (big H.high z) (ha.unused z))
  have he : formula (raw N z A) = formula (tagged N 0 [] A) := by rw [raw,parse_tag,parse_tag]
  have hm : normal (raw N z A) = normal (tagged N 0 [] A) := by rw [normal,normal,he]
  rw [hm,canonical_tag]
  exact normal_unit (skip_name _ (by decide) (ha.clear H.high).1)

end QGCT.Consistency.Anchor
