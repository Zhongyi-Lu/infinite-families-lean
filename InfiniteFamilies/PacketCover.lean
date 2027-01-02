import InfiniteFamilies.PacketCriterion

/-! Glue very small tails onto any given face. Each pivot in a face
may choose a different packet to cover its strict tail, up to a small error. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Packets
variable {φ : SubmeasureCode} {K F : Set (Finset ℕ)} {A : Set ℕ} {x : ℕ → ℝ}

def remainder (s : Finset ℕ) (i : ℕ) (t : Finset ℕ) := (s.filter (i < ·)) \ t

def tolerance (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)

theorem tol_pos (i : ℕ) : 0 < tolerance i := by unfold tolerance; positivity

theorem tol_anti : Antitone tolerance :=
  fun _ _ le => one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem tol_small {δ : ℝ} (p : 0 < δ) : ∃ i, tolerance i ≤ δ := by
  obtain ⟨i,gt⟩ := exists_nat_gt (1/δ)
  refine ⟨i,?_⟩
  rw [tolerance,div_le_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ p).mp gt]

def cover (φ : SubmeasureCode) (K : Set (Finset ℕ)) : Set (Finset ℕ) :=
  {s | ∀ i ∈ s, ∃ t ∈ K, φ.val (remainder s i t) < tolerance i}

theorem extends_packets {t : Finset ℕ} (ht : t ∈ K) : t ∈ cover φ K := by
  intro i _
  refine ⟨t,ht,?_⟩
  rw [remainder,sdiff_eq_empty_iff_subset.mpr (filter_subset _ _),φ.zero]
  exact tol_pos _

theorem cover_full (φ : SubmeasureCode) (empty : ∅ ∈ K) : FullCover (cover φ K) := by
  constructor
  · intro i j hj
    rw [mem_singleton.mp hj]
    exact ⟨∅,empty,by simpa [remainder,filter_singleton,φ.zero] using tol_pos i⟩
  intro s hs u sub i hi
  obtain ⟨t,ht,b⟩ := hs i (sub hi)
  exact ⟨t,ht,(φ.mono (sdiff_subset_sdiff (filter_subset_filter _ sub) Subset.rfl)).trans_lt b⟩

theorem attach_tail {s : Finset ℕ} (hs : s ∈ cover φ K) (a : ExhCode φ A) :
    ∃ N : ℕ, ∀ u ∈ cover φ K, (u : Set ℕ) ⊆ A → (∀ i ∈ u, N ≤ i) →
      Disjoint s u ∧ s ∪ u ∈ cover φ K := by
  have ex (i) (hi : i ∈ s) : ∃ N : ℕ, ∀ u : Finset ℕ, (u : Set ℕ) ⊆ A →
      (∀ j ∈ u, N ≤ j) → ∃ t ∈ K, φ.val (remainder (s ∪ u) i t) < tolerance i := by
    obtain ⟨t,ht,b⟩ := hs i hi
    obtain ⟨N,bound⟩ := a _ (half_pos (sub_pos.mpr b))
    refine ⟨N,fun u sub late => ⟨t,ht,?_⟩⟩
    have inc : remainder (s ∪ u) i t ⊆ remainder s i t ∪ u := by
      intro x hx
      obtain ⟨l,r⟩ := mem_sdiff.mp hx
      obtain ⟨m,p⟩ := mem_filter.mp l
      rcases mem_union.mp m with h|h
      · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨h,p⟩,r⟩))
      exact mem_union.mpr (.inr h)
    apply (φ.mono inc).trans_lt
    apply (φ.union _ _).trans_lt
    linarith [bound u sub late]
  choose! f ok using ex
  refine ⟨max (s.sup id + 1) (s.sup f),fun u hu sub late => ?_⟩
  have earlier (i) (hi : i ∈ s) (j) (hj : j ∈ u) : i < j :=
    (Nat.succ_le_succ (le_sup (f := id) hi)).trans ((le_max_left _ _).trans (late _ hj))
  refine ⟨disjoint_left.mpr (fun i hi h => (lt_irrefl i) (earlier i hi i h)),?_⟩
  intro i hi
  rcases mem_union.mp hi with l|r
  · exact ok i l u sub fun j hj => (le_sup (f := f) l).trans ((le_max_right _ _).trans (late j hj))
  obtain ⟨t,ht,b⟩ := hu i r
  refine ⟨t,ht,lt_of_le_of_lt (φ.mono ?_) b⟩
  intro j hj
  obtain ⟨m,nt⟩ := mem_sdiff.mp hj
  obtain ⟨a',lt⟩ := mem_filter.mp m
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_union.mp a').resolve_left
    (fun h => lt.asymm (earlier j h i r)),lt⟩,nt⟩

theorem tight_on_small (empty : ∅ ∈ K) (a : ExhCode φ A) : Tight (cover φ K) A := by
  intro x b bound ε p
  let V := {y : ℝ | ∃ t ∈ cover φ K, (t : Set ℕ) ⊆ A ∧ y = mass t x}
  have ne : V.Nonempty := ⟨_,∅,extends_packets empty,by simp,rfl⟩
  have bd : BddAbove V := by
    refine ⟨b,?_⟩
    rintro _ ⟨t,ht,sub,rfl⟩
    exact bound t ht sub
  obtain ⟨_,⟨s,hs,ss,rfl⟩,near⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup V) p)
  obtain ⟨N,join⟩ := attach_tail hs a
  refine ⟨range N,fun u hu sub d => ?_⟩
  obtain ⟨dis,mem⟩ := join u hu sub (fun _ hi =>
    le_of_not_gt (fun h => disjoint_left.mp d hi (mem_range.mpr h)))
  have le := le_csSup bd (show mass (s ∪ u) x ∈ V from
    ⟨_,mem,by rw [coe_union]; exact Set.union_subset ss sub,rfl⟩)
  rw [mass_union dis] at le
  linarith

end Packets
end
end InfiniteFamilies.Coordinate
