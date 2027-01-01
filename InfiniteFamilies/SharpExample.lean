import InfiniteFamilies.SharpLower
import InfiniteFamilies.SparseTraces

/-!
A single variable-block family witnesses the sharp lower bounds for every
increase of a given local cost. Widely spaced coordinates expose missing
tests, even when a finite common prefix is needed to realize the spectrum.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {v : ℕ → ℕ}

/-- A common prefix realizes the minimum spectral value. On the remaining
coordinates, sufficiently separated faces are short at each of their points. -/
private theorem exists_spaced_example (hS : S.Infinite) (hv : Monotone v) (pos : ∀ i, 0 < v i) :
    ∃ (K : Set (Set ℕ)) (m : ℕ) (s : ℕ → ℕ), TracePresentation S K ∧
      BudgetMatches (failureEdges K) v ∧ Monotone s ∧
      ∀ (i : ℕ) (t : Finset ℕ), m + i ∈ t → (t : Set ℕ) ∈ K →
        (∀ j ∈ t, m ≤ j) → (∀ j ∈ t, ∀ l ∈ t, j < l → j + s (v i) ≤ l) →
        t.card < v i := by
  let f := Nat.nth (fun n => n ∈ S)
  have mono : StrictMono f := Nat.nth_strictMono (p := fun n => n ∈ S) hS
  have hr : Set.range f = S := Nat.range_nth_of_infinite (p := fun n => n ∈ S) hS
  let m := f 0
  have le (j : ℕ) : m ≤ f j := mono.monotone (Nat.zero_le _)
  let s := fun i => f i - m
  have hs : StrictMono s := by
    intro i j hij
    have := le i
    have := mono hij
    unfold s
    omega
  let g := fun i => v i - 1
  have hg : Monotone g := fun _ _ h => Nat.sub_le_sub_right (hv h) 1
  obtain ⟨T, ht, hf, size, cover, sparse⟩ :=
    exists_variable_blocks s g hs (Nat.sub_self _) hg
  let a : ℕ ↪ ℕ := ⟨fun i => m + i, fun _ _ he => Nat.add_left_cancel he⟩
  let P (b : Branch) := Set.Iio m ∪ a '' T b
  let K := {t : Set ℕ | ∃ b, t ⊆ P b}
  have head := Set.finite_Iio m
  have split (i : ℕ) : i < m ∨ ∃ j, a j = i := by
    rcases lt_or_ge i m with hi | hi
    · exact Or.inl hi
    · exact Or.inr ⟨i - m, Nat.add_sub_of_le hi⟩
  have mem (b : Branch) (i : ℕ) : a i ∈ P b ↔ i ∈ T b := by
    constructor
    · intro hi
      obtain ⟨j, hj, he⟩ := hi.resolve_left (not_lt.mpr (Nat.le_add_right m i))
      exact a.injective he ▸ hj
    · exact fun hi => Or.inr ⟨i, hi, rfl⟩
  refine ⟨K, m, s, ⟨P, ?_, fun b => head.union ((hf b).image _), ?_, fun _ => Iff.rfl⟩,
    ?_, hs.monotone, ?_⟩
  · intro i
    rcases split i with hi | ⟨j, rfl⟩
    · have eq : {b | i ∈ P b} = Set.univ := Set.eq_univ_of_forall fun _ => Or.inl hi
      rw [eq]
      exact isClopen_univ
    · simpa only [mem] using ht j
  · intro b
    have dis : Disjoint (Set.Iio m) (a '' T b) := by
      apply Set.disjoint_left.mpr
      rintro _ hi ⟨j, _, rfl⟩
      exact (not_lt.mpr (Nat.le_add_right m j)) hi
    obtain ⟨j, hj, _⟩ := size b
    have card : (Set.Iio m).ncard = m := by
      rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
    unfold P
    rw [Set.ncard_union_eq dis head ((hf b).image _), card,
      Set.ncard_image_of_injective _ a.injective, hj,
      show m + s j = f j from Nat.add_sub_of_le (le j)]
    exact hr ▸ Set.mem_range_self j
  · apply OrderedHits.budget (σ := a) _ hv
    intro D k
    apply not_iff_not.mp
    rw [failureEdges, not_hits_minimalEdges_iff]
    push Not
    have law := traceThreshold_of_spacing s cover sparse a D k
    constructor
    · rintro ⟨t, hk, hd, bad⟩
      let u := t.preimage a a.injective.injOn
      have maps (i : ℕ) : i ∈ u ↔ a i ∈ t := Finset.mem_preimage
      have miss (b) : ¬ (u : Set ℕ) ⊆ T b := by
        intro hb
        apply bad
        refine ⟨b, fun i hi => ?_⟩
        rcases split i with hlt | ⟨j, rfl⟩
        · exact Or.inl hlt
        · exact (mem b j).mpr (hb ((maps j).mpr hi))
      obtain ⟨i, hi, lt⟩ := law.mp ⟨u, (Finset.card_le_card_of_injOn a
        (fun i hi => (maps i).mp hi) a.injective.injOn).trans hk,
        fun i hi => Finset.disjoint_left.mp hd ((maps i).mp hi), miss⟩
      exact ⟨i, by unfold g at lt; have := pos i; omega, hi⟩
    · rintro ⟨i, hi, hd⟩
      obtain ⟨t, hk, ht', bad⟩ := law.mpr ⟨i, hd, by unfold g; have := pos i; omega⟩
      refine ⟨t.image a, Finset.card_image_le.trans hk, Finset.disjoint_left.mpr ?_, ?_⟩
      · intro j hj
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
        exact ht' l hl
      · rintro ⟨b, hb⟩
        exact bad b fun j hj => (mem b j).mp (hb (Finset.mem_image_of_mem a hj))
  · rintro i t hit ⟨b, hb⟩ late gap
    have sub : (↑(t.image (· - m)) : Set ℕ) ⊆ T b := by
      intro j hj
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
      apply (mem b _).mp
      change m + (l - m) ∈ P b
      rw [Nat.add_sub_of_le (late _ hl)]
      exact hb hl
    have sm := sparse b i ((mem b i).mp (hb hit)) _ sub (by
      intro j hj l hl lt
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hl
      have := gap x hx y hy (by omega)
      have := hs.monotone (show g i ≤ v i from Nat.sub_le _ _)
      have := late x hx
      omega)
    have inj : Set.InjOn (fun j => j - m) (t : Set ℕ) := by
      intro x hx y hy eq
      have := late x hx
      have := late y hy
      dsimp at eq
      omega
    rw [Finset.card_image_of_injOn inj] at sm
    have := pos i
    unfold g at sm
    omega

/-- Every starting coordinate lies on an infinite arithmetic progression
whose distinct points are separated by at least the prescribed distance. -/
private theorem spaced_progression (x d : ℕ) :
    ∃ U : Set ℕ, U.Infinite ∧ x ∈ U ∧ (∀ j ∈ U, x ≤ j) ∧
      ∀ j ∈ U, ∀ l ∈ U, j < l → j + d ≤ l := by
  let a (i : ℕ) := x + (d+1)*i
  have ha : StrictMono a := fun _ _ h =>
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos _)) _
  refine ⟨Set.range a, Set.infinite_range_of_injective ha.injective,
    ⟨0, by simp [a]⟩, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact Nat.le_add_right _ _
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ lt
    have h : a (i+1) ≤ a j := ha.monotone (ha.lt_iff_lt.mp lt)
    simp only [a, Nat.mul_succ] at h ⊢
    omega

/-- For each prescribed initial profile there is one family witnessing
both sharp bounds. An increase above the entire profile forces p spectral
levels. A pointwise increase forces p-1 strictly positive spectral levels.
Neither conclusion requires that the new family contain the original one. -/
theorem exists_sharp_example (hS : S.Infinite) (hv : Monotone v) (pos : ∀ i, 0 < v i)
    [Decidable (0 ∈ S)] :
    ∃ K, TracePresentation S K ∧ BudgetMatches (failureEdges K) v ∧
      (∀ {L : Set (Set ℕ)} {u : ℕ → ℕ} {p r : ℕ}, TracePresentation S L →
        BudgetMatches (failureEdges L) u → u r = p → (∀ i, v i < p) →
        ∃ a ∈ L, a ∉ K ∧ Nat.nth (· ∈ S) (p - 1) ≤ a.ncard) ∧
      (∀ {L : Set (Set ℕ)} {u : ℕ → ℕ} {p r : ℕ}, TracePresentation S L →
        BudgetMatches (failureEdges L) u → u r = p → v r < p →
        ∃ a ∈ L, a ∉ K ∧ Nat.nth (· ∈ S) (p - 2 + if 0 ∈ S then 1 else 0) ≤ a.ncard) := by
  obtain ⟨K, m, s, hk, hb, hs, bound⟩ := exists_spaced_example hS hv pos
  refine ⟨K, hk, hb, ?_, ?_⟩
  · intro L u p r hl hu he below
    have hp : 2 ≤ p := by have := pos r; have := below r; omega
    obtain ⟨U, inf, _, late, gap⟩ := spaced_progression m (s p)
    apply exists_large_new_face_of_infinite hS hk hl hu hp he U inf
    intro t sub card mem
    have ne : t.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := ne
    have hit : m + (x - m) ∈ t := by
      rw [Nat.add_sub_of_le (late x (sub hx))]
      exact hx
    have lt := below (x - m)
    have sm := bound _ _ hit mem (fun j hj => late j (sub hj)) (fun j hj l hlt lt' =>
      (Nat.add_le_add_left (hs lt.le) j).trans (gap j (sub hj) l (sub hlt) lt'))
    omega
  · intro L u p r hl hu he lt
    have hp : 2 ≤ p := by have := pos r; omega
    apply exists_large_new_face_of_singleton hS hk hl hu hp he
    intro D hd
    have inc : Function.Injective (fun i : ℕ => m + i) := fun _ _ h => Nat.add_left_cancel h
    have more : D.card < ((Finset.range (r+1)).image (fun i => m + i)).card := by
      rw [Finset.card_image_of_injective _ inc, Finset.card_range]
      omega
    obtain ⟨x, hx, free⟩ := Finset.exists_mem_notMem_of_card_lt_card more
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have low := (hv (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans_lt lt
    obtain ⟨U, inf, start, late, gap⟩ := spaced_progression (m+i) (s (v i))
    refine ⟨m+i, free, U, inf, ?_⟩
    intro t sub out card mem
    have sub' : (↑(insert (m+i) t) : Set ℕ) ⊆ U := by
      intro j hj
      exact (Finset.mem_insert.mp hj).elim (by rintro rfl; exact start) (fun h => sub h)
    rw [← Finset.coe_insert] at mem
    have sm := bound i (insert (m+i) t) (Finset.mem_insert_self _ _) mem
      (fun j hj => (Nat.le_add_right m i).trans (late j (sub' hj)))
      (fun j hj l hl' => gap j (sub' hj) l (sub' hl'))
    rw [Finset.card_insert_of_notMem out] at sm
    omega

end InfiniteFamilies
