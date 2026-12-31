import InfiniteFamilies.Maximal
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Ring.Parity

/-! Even maximal patterns can converge to a pattern of odd size. -/

namespace InfiniteFamilies

open Filter Topology

/-- All subsets of edges of the infinite star with center 0. -/
def starPatterns : Set (Set ℕ) := {s | ∃ n : ℕ, s ⊆ {0, n + 1}}

private theorem star_closed : IsClosed {b : Branch | {i | b i = true} ∈ starPatterns} := by
  let V (i : ℕ) := {b : Branch | b (i + 1) = true}
  have hv (i : ℕ) : IsOpen (V i) := by
    change IsOpen ((fun b : Branch => b (i + 1)) ⁻¹' {true})
    exact (isClopen_discrete {true}).isOpen.preimage (continuous_apply (i + 1))
  have eq : {b : Branch | {i | b i = true} ∈ starPatterns} =
      ⋂ i : ℕ, ⋂ j : ℕ, ⋂ (_ : i ≠ j), (V i ∩ V j)ᶜ := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff]
    constructor
    · rintro ⟨n, hn⟩ i j hij ⟨hi, hj⟩
      have hi' : i = n := by simpa using hn (a := i + 1) hi
      have hj' : j = n := by simpa using hn (a := j + 1) hj
      exact hij (hi'.trans hj'.symm)
    · intro h
      by_cases hex : ∃ n, b ∈ V n
      · obtain ⟨n, hn⟩ := hex
        refine ⟨n, ?_⟩
        rintro (_ | i) hi
        · simp
        · have he : i = n := by_contra fun hne => h i n hne ⟨hi, hn⟩
          simp [he]
      · refine ⟨0, ?_⟩
        rintro (_ | i) hi
        · simp
        · exact (hex ⟨i, hi⟩).elim
  rw [eq]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => ((hv i).inter (hv j)).isClosed_compl

private theorem support_indicator (s : Set ℕ) : {i | s.boolIndicator i = true} = s :=
  s.preimage_boolIndicator_true

private theorem star_maximal (n : ℕ) :
    ({0, n + 1} : Set ℕ).boolIndicator ∈ maximalPatterns starPatterns := by
  unfold maximalPatterns
  rw [Set.mem_ofPred_eq, support_indicator]
  refine ⟨⟨n, Set.Subset.refl _⟩, ?_⟩
  rintro t ⟨m, hm⟩ ht
  have he : n = m := by simpa using hm (ht (by simp : n + 1 ∈ ({0, n + 1} : Set ℕ)))
  exact he.symm ▸ hm

/-- All maximal members have even size, but their limit at the center has size one.
Thus parity on maximal members alone cannot guarantee parity on their closure. -/
theorem star_obstruction :
    (∅ ∈ starPatterns ∧ (∀ s ∈ starPatterns, s.Finite) ∧
      (∀ s ∈ starPatterns, ∀ t : Set ℕ, t ⊆ s → t ∈ starPatterns) ∧
      IsClosed {b : Branch | {i | b i = true} ∈ starPatterns}) ∧
    (∀ b ∈ maximalPatterns starPatterns, Even ({i | b i = true} : Set ℕ).ncard) ∧
    ∃ b ∈ closure (maximalPatterns starPatterns), ¬ Even ({i | b i = true} : Set ℕ).ncard := by
  refine ⟨⟨⟨0, Set.empty_subset _⟩, ?_, ?_, star_closed⟩, ?_,
    ({0} : Set ℕ).boolIndicator, ?_, ?_⟩
  · rintro s ⟨n, hn⟩
    exact ((Set.finite_singleton (n + 1)).insert 0).subset hn
  · rintro s ⟨n, hn⟩ t ht
    exact ⟨n, ht.trans hn⟩
  · rintro b ⟨⟨n, hn⟩, hmax⟩
    have eq := Set.Subset.antisymm hn (hmax _ ⟨n, Set.Subset.refl _⟩ hn)
    rw [eq, Set.ncard_pair (by simp), Nat.even_iff]
  · have hlim : Tendsto (fun n : ℕ => ({0, n + 1} : Set ℕ).boolIndicator)
        atTop (𝓝 ({0} : Set ℕ).boolIndicator) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop i] with n hn
      rw [Bool.eq_iff_iff, ← Set.mem_iff_boolIndicator, ← Set.mem_iff_boolIndicator]
      simp [show i ≠ n + 1 by omega]
    exact mem_closure_of_tendsto hlim (Eventually.of_forall star_maximal)
  · rw [support_indicator, Set.ncard_singleton, Nat.even_iff]
    decide

end InfiniteFamilies
