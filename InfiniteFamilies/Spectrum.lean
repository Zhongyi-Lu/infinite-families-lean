import InfiniteFamilies.Weighted
import InfiniteFamilies.Embedding
import InfiniteFamilies.Cardinality
import Mathlib.Data.Nat.Nth

/-! Exact intersection sizes for a closed copy of Cantor space in the powerset of ℕ. -/

namespace InfiniteFamilies

open Topology Cardinal

variable (e : (ℕ × List Bool) ↪ ℕ) (d : ℕ → ℕ)

/-- A valid label tests one cylinder. An unused or wrongly sized label tests the empty set. -/
theorem weightedPath_test (i : ℕ) :
    {x | i ∈ weightedPath e d x} = ∅ ∨
      ∃ w : List Bool, {x | i ∈ weightedPath e d x} = cylinder w := by
  rcases Set.eq_empty_or_nonempty {x | i ∈ weightedPath e d x} with h | ⟨x, k, rfl⟩
  · exact Or.inl h
  right
  refine ⟨node x (d k), ?_⟩
  ext y
  rw [mem_cylinder_iff, length_node]
  constructor
  · rintro ⟨l, hl⟩
    have hlk : l = k := congrArg Prod.fst (e.injective hl)
    subst l
    exact congrArg Prod.snd (e.injective hl)
  · intro h
    exact ⟨k, congrArg (fun w => e (k, w)) h⟩

theorem weightedPath_continuous : Continuous (code (weightedPath e d)) := by
  apply (continuous_code_iff _).mpr
  intro i
  rcases weightedPath_test e d i with h | ⟨s, h⟩
  · rw [h]
    exact isClopen_empty
  · rw [h]
    exact isClopen_cylinder s

/-- The encoding separates all points exactly when it samples unbounded depths. -/
theorem weightedPath_closedEmbedding_iff :
    IsClosedEmbedding (code (weightedPath e d)) ↔ ∀ j, ∃ k, j < d k := by
  constructor
  · intro h j
    by_contra! hbound
    obtain ⟨x, y, hbefore, hdiff⟩ := exists_first_diff j
    have he : weightedPath e d x = weightedPath e d y := by
      unfold weightedPath
      congr 1
      funext k
      have heq : node x (d k) = node y (d k) := by
        unfold node
        apply congrArg List.ofFn
        exact funext fun i => hbefore i.val (i.isLt.trans_le (hbound k))
      rw [heq]
    have he' : code (weightedPath e d) x = code (weightedPath e d) y :=
      congrArg Set.boolIndicator he
    exact hdiff (congrFun (h.injective he') j)
  · intro hs
    apply (weightedPath_continuous e d).isClosedEmbedding
    intro x y he
    funext j
    obtain ⟨k, hk⟩ := hs j
    have hx : e (k, node x (d k)) ∈ weightedPath e d x := ⟨k, rfl⟩
    rw [← code_true_iff, he, code_true_iff] at hx
    obtain ⟨l, hl⟩ := hx
    have hlk : l = k := congrArg Prod.fst (e.injective hl)
    subst l
    have heq : node y (d k) = node x (d k) := congrArg Prod.snd (e.injective hl)
    exact (congrFun (List.ofFn_injective heq) ⟨j, hk⟩).symm

/-- Only intersections of distinct members are counted, and they must be finite. -/
def spectrum (F : Branch → Set ℕ) : Set ℕ :=
  {m | ∃ x y, x ≠ y ∧ (F x ∩ F y).Finite ∧ (F x ∩ F y).ncard = m}

theorem weightedPath_spectrum {s : ℕ → ℕ} (hs : StrictMono s) :
    spectrum (weightedPath e (weightedDepth hs)) = Set.range s := by
  ext m
  constructor
  · rintro ⟨x, y, hne, _, hcard⟩
    obtain ⟨j, hbefore, hdiff⟩ := first_diff_of_ne hne
    exact ⟨j, (weightedPath_inter e hs hbefore hdiff).2.symm.trans hcard⟩
  · rintro ⟨j, rfl⟩
    exact weightedPath_realizes e hs j

/-- The classification with all sizes attained and the realizing family topologically closed. -/
theorem infinite_iff_closed_spectrum (S : Set ℕ) :
    S.Infinite ↔ ∃ F : Branch → Set ℕ, IsFamily Set.univ F ∧
      IsClosedEmbedding (code F) ∧ #(Set.range F) = 𝔠 ∧ spectrum F = S := by
  constructor
  · intro hS
    let s := Nat.nth (fun m => m ∈ S)
    have hs : StrictMono s := Nat.nth_strictMono (p := fun m => m ∈ S) hS
    have hr : Set.range s = S := Nat.range_nth_of_infinite (p := fun m => m ∈ S) hS
    let label : (ℕ × List Bool) ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
    have hf := weightedPath_family label hs
    refine ⟨_, hf, ?_, hf.mk_range, (weightedPath_spectrum label hs).trans hr⟩
    apply (weightedPath_closedEmbedding_iff label _).mpr
    intro j
    exact ⟨s j, lt_of_not_ge fun h => (lt_irrefl _)
      ((weightedDepth_le_iff hs (s j) j).mp h)⟩
  · rintro ⟨F, hf, _, _, rfl⟩
    apply hf.infinite_of_spectrum
    exact fun x y hne => ⟨x, y, hne, hf.finiteInter x y hne, rfl⟩

/-- The weak formulation only asks for allowed sizes, no topological hypothesis. -/
theorem infinite_iff_allowed_intersections (S : Set ℕ) :
    S.Infinite ↔ ∃ 𝒜 : Set (Set ℕ), #𝒜 = 𝔠 ∧ (∀ s ∈ 𝒜, s.Infinite) ∧
      𝒜.Pairwise fun s t => (s ∩ t).Finite ∧ (s ∩ t).ncard ∈ S := by
  constructor
  · intro h
    obtain ⟨F, hf, _, hcard, hspec⟩ := (infinite_iff_closed_spectrum S).mp h
    refine ⟨Set.range F, hcard, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact hf.infinite x
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hn
      have hne : x ≠ y := fun hxy => hn (congrArg F hxy)
      rw [← hspec]
      exact ⟨hf.finiteInter x y hne, x, y, hne, hf.finiteInter x y hne, rfl⟩
  · rintro ⟨_, hcard, hinf, hp⟩
    exact infinite_of_continuum hcard hinf hp

end InfiniteFamilies
