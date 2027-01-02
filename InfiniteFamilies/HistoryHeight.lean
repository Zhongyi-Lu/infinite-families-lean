import InfiniteFamilies.HistoryQuotient
import InfiniteFamilies.FiniteDerivativeBounds

/-! The first infinite derivative consists only of the empty face.
The separate cardinality bounds give the upper estimate. A single
all-success path supplies arbitrarily large finite ranks. -/
namespace InfiniteFamilies.Coordinate.History
open Finset Filter Topology
open scoped Classical lp
noncomputable section
variable {s t h : Finset ℕ} {i j k n N : ℕ} {x g : ℕ → ℝ} {a b : ℝ}

def chain : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 => insert (node n (chain n) 0) (chain n)

theorem chain_valid (n) : chain n ∈ states n := by
  induction n with
  | zero => simp [chain,states]
  | succ n ih => exact jump ih (mem_range.mpr (size_pos _))

theorem chain_mono : Monotone chain := monotone_nat_of_le_succ fun _ => subset_insert _ _

def ray (n : ℕ) (k : ℕ) := node (n+k) (chain (n+k)) 0

theorem ray_infinite (n) : (Set.range (ray n)).Infinite := by
  apply Set.infinite_range_of_injective
  intro i j eq
  exact Nat.add_left_cancel (node_inj eq).1

theorem ray_face (sub : (s : Set ℕ) ⊆ Set.range (ray n)) (l : s.card ≤ n) :
    s ∈ family := by
  refine Or.inr ⟨⟨_,_,chain_valid (s.sup level + 1),?_⟩,fun i hi => ?_⟩
  · intro i hi
    have a : level i + 1 ≤ s.sup level + 1 := Nat.succ_le_succ (le_sup hi)
    apply chain_mono a
    obtain ⟨k,rfl⟩ := sub hi
    simp [ray,level_node,chain]
  have a : n ≤ level i := by
    obtain ⟨k,rfl⟩ := sub hi
    simp [ray,level_node]
  exact l.trans (a.trans (Nat.lt_pow_self (by decide : 1 < 4)).le)

theorem omega_derivative :
    (⋂ n : ℕ, derivedSet^[n] (plot family)) = {(∅ : Set ℕ).boolIndicator} := by
  have fin : ∀ x ∈ plot family, {i | x i = true}.Finite := by
    rintro x ⟨s,_,e⟩
    change (bits x).Finite
    rw [e]
    exact finite_toSet _
  ext x
  rw [Set.mem_iInter,Set.mem_singleton_iff]
  constructor
  · intro a
    have empty : bits x = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨b,g⟩ := local_size i
      obtain ⟨y,⟨s,m,e⟩,sub,l⟩ := iterated_derivedSet_large_superset closed fin _ (a (b+1))
      have is : i ∈ (s : Set ℕ) := by rw [← e]; exact sub hi
      change (bits x).ncard + (b+1) ≤ (bits y).ncard at l
      rw [e,Set.ncard_coe_finset] at l
      have := g _ m is
      omega
    rw [← empty]
    funext i
    apply Bool.eq_iff_iff.mpr
    change i ∈ bits x ↔ i ∈ bits (bits x).boolIndicator
    rw [bits_indicator]
  rintro rfl n
  apply iterated_derivedSet_of_pool (ray_infinite n) Set.finite_empty
  intro t sub l
  rw [Set.empty_union]
  exact ⟨t,ray_face sub l,bits_indicator _⟩

theorem sharp_example :
    ∃ (F : Set (Finset ℕ)) (hf : FullCover F), IsCompact (plot F) ∧
      (⋂ n : ℕ, derivedSet^[n] (plot F)) = {(∅ : Set ℕ).boolIndicator} ∧
      Dual.LocalSize F ∧ ¬ Dual.OneSaturated hf ∧
        ∃ T : Dual.X hf →L[ℝ] ℓ²(ℕ,ℝ), Function.Surjective T :=
  ⟨family,cover,closed.isCompact,omega_derivative,local_size,not_saturated,quotient,quotient_onto⟩

end
end InfiniteFamilies.Coordinate.History
