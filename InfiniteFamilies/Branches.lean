import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.List

/-! Almost disjoint families indexed by the branches of a binary tree. -/

namespace InfiniteFamilies

abbrev Branch := ℕ → Bool

/-- A family of infinite subsets of A with pairwise finite intersections. -/
structure IsFamily (A : Set ℕ) (F : Branch → Set ℕ) : Prop where
  inside : ∀ x, F x ⊆ A
  infinite : ∀ x, (F x).Infinite
  finiteInter : ∀ x y, x ≠ y → (F x ∩ F y).Finite

theorem IsFamily.injective {A : Set ℕ} {F : Branch → Set ℕ} (h : IsFamily A F) :
    Function.Injective F := by
  intro x y heq
  by_contra hne
  have hfin := h.finiteInter x y hne
  rw [← heq, Set.inter_self] at hfin
  exact h.infinite x hfin

/-- The empty word is included at depth zero. -/
def node (x : Branch) (n : ℕ) : List Bool :=
  List.ofFn fun i : Fin n => x i.val

@[simp] theorem length_node (x : Branch) (n : ℕ) : (node x n).length = n := by
  simp [node]

variable (e : List Bool ↪ ℕ)

def path (x : Branch) : Set ℕ := Set.range (fun n => e (node x n))

theorem path_infinite (x : Branch) : (path e x).Infinite := by
  unfold path
  apply Set.infinite_range_of_injective
  intro m n h
  simpa only [length_node] using congrArg List.length (e.injective h)

theorem path_finite_inter {x y : Branch} (hne : x ≠ y) :
    (path e x ∩ path e y).Finite := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  apply ((Set.finite_Iic_nat k).image (fun n => e (node x n))).subset
  rintro _ ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩
  refine ⟨n, ?_, rfl⟩
  change n ≤ k
  have heq : node y m = node x n := e.injective hm
  have hmn : m = n := by simpa only [length_node] using congrArg List.length heq
  subst m
  unfold node at heq
  have hf := List.ofFn_injective heq
  exact le_of_not_gt fun h => hk (congrFun hf ⟨k, h⟩).symm

/-- Membership in an ambient set is inherited from any labeling into it. -/
theorem family_of_label {A : Set ℕ} (h : ∀ s, e s ∈ A) : IsFamily A (path e) := by
  refine ⟨?_, path_infinite e, fun _ _ hne => path_finite_inter e hne⟩
  rintro x _ ⟨n, rfl⟩
  exact h (node x n)

/-- No arithmetic assumptions on the infinite base set are needed. -/
theorem exists_family {A : Set ℕ} (hA : A.Infinite) :
    ∃ F : Branch → Set ℕ, IsFamily A F := by
  let code : List Bool ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  let labels := code.trans (hA.natEmbedding A)
  let e' := labels.trans (Function.Embedding.subtype (· ∈ A))
  exact ⟨path e', family_of_label e' (fun s => (labels s).property)⟩

end InfiniteFamilies
