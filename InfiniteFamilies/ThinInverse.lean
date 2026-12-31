import InfiniteFamilies.SelectiveInverse
import InfiniteFamilies.ThinLayers

/-!
Selective inverse constructions with restrictions after the first
prefix outside L. Forbidding adjacent labels beyond such a prefix keeps
uniform tail extensions unchanged. Restricting later labels to a set
with infinite complement keeps the strong limit unchanged. Neither
restriction applies to the original family.
-/

namespace InfiniteFamilies

variable {S P : Set ℕ} {G L K : Set (Set ℕ)} {strong : Prop}

/-- A countable diagonal choice. Reserve a strictly increasing sequence
of labels. In each intervening gap, keep an allowed new point for every
admissible subset of the preceding initial segment. -/
theorem exists_coinfinite_insertion_pool
    (grow : ∀ A ∈ G, A.Finite → ∀ n : ℕ, ∃ i ≥ n, insert i A ∈ G) :
    ∃ P : Set ℕ, Pᶜ.Infinite ∧
      ∀ A ∈ G, A.Finite → ∀ n : ℕ, ∃ i ≥ n, i ∈ P ∧ insert i A ∈ G := by
  have pick (s : Finset ℕ) (m : ℕ) :
      ∃ i > m, (s : Set ℕ) ∈ G → insert i (s : Set ℕ) ∈ G := by
    by_cases hs : (s : Set ℕ) ∈ G
    · obtain ⟨i, hi, ext⟩ := grow _ hs s.finite_toSet (m+1)
      exact ⟨i, hi, fun _ => ext⟩
    · exact ⟨m+1, Nat.lt_succ_self _, fun h => (hs h).elim⟩
  choose f late good using pick
  let step (m : ℕ) := max m ((Finset.range m).powerset.sup fun s => f s m) + 1
  let b (j : ℕ) := step^[j] 0
  have next (j : ℕ) : b (j+1) = step (b j) := Function.iterate_succ_apply' step j 0
  have inc : StrictMono b := by
    apply strictMono_nat_of_lt_succ
    intro j
    rw [next]
    exact Nat.lt_succ_of_le (le_max_left _ _)
  refine ⟨(Set.range b)ᶜ, by rw [compl_compl]; exact Set.infinite_range_of_injective inc.injective,
    fun A ha hf n => ?_⟩
  obtain ⟨m, hm⟩ := hf.exists_le
  obtain ⟨s, rfl⟩ := hf.exists_finset_coe
  let j := max n (m+1)
  have sub : s ∈ (Finset.range (b j)).powerset := by
    refine Finset.mem_powerset.mpr fun i hi => Finset.mem_range.mpr ?_
    exact ((hm _ hi).trans_lt (Nat.lt_succ_self _)).trans_le
      ((le_max_right _ _).trans (inc.id_le j))
  have lo := late s (b j)
  have hi : f s (b j) < b (j+1) := by
    rw [next]
    exact Nat.lt_succ_of_le ((Finset.le_sup (f := fun t => f t (b j)) sub).trans
      (le_max_right _ _))
  refine ⟨f s (b j), ((le_max_left _ _).trans (inc.id_le j)).trans lo.le, ?_, good _ _ ha⟩
  rintro ⟨k, eq⟩
  rw [← eq] at lo hi
  rcases le_or_gt k j with le | gt
  · exact lo.not_ge (inc.monotone le)
  · exact hi.not_ge (inc.monotone gt)

/-- Switch on the restrictions only after the current prefix leaves L.
The first departure can use an unrestricted label. -/
private def thinPermission (G L : Set (Set ℕ)) (P : Set ℕ) : Set (Set ℕ) :=
  {A | A ∈ G ∧ ∀ n : ℕ, A ∩ Set.Iio n ∉ L →
    (∀ i ≥ n, i ∈ A → i+1 ∉ A) ∧
    (∀ i ≥ n, i ∈ A → i ∈ P)}

private theorem thinPermission_down
    (dg : ∀ A ∈ G, ∀ B : Set ℕ, B ⊆ A → B ∈ G)
    (dl : ∀ A ∈ L, ∀ B : Set ℕ, B ⊆ A → B ∈ L) :
    ∀ A ∈ thinPermission G L P, ∀ B : Set ℕ, B ⊆ A → B ∈ thinPermission G L P := by
  intro A ha B sub
  refine ⟨dg _ ha.1 _ sub, fun n bad => ?_⟩
  obtain ⟨sep, pool⟩ := ha.2 n (fun h => bad (dl _ h _ (Set.inter_subset_inter_left _ sub)))
  exact ⟨fun i hi h h' => sep i hi (sub h) (sub h'), fun i hi h => pool i hi (sub h)⟩

/-- Beyond the old support plus a gap, a fresh label cannot create an
adjacent pair. Any new prefix failure using the label occurs after it. -/
private theorem thinPermission_grow
    (grow : ∀ A ∈ G, A.Finite → (∀ n : ℕ, ∃ i ≥ n, i ∈ P ∧ insert i A ∈ G) ∧
      (strong → ∃ d : ℕ, ∀ i ≥ d, i ∈ P ∧ insert i A ∈ G)) :
    ∀ A ∈ thinPermission G L P, A.Finite →
      (∀ n : ℕ, ∃ i ≥ n, insert i A ∈ thinPermission G L P) ∧
      (strong → ∃ n : ℕ, ∀ i ≥ n, insert i A ∈ thinPermission G L P) := by
  intro A ha hf
  obtain ⟨weak, all⟩ := grow A ha.1 hf
  obtain ⟨m, hm⟩ := hf.exists_le
  have add (i : ℕ) (fresh : m + 2 ≤ i) (allowed : i ∈ P ∧ insert i A ∈ G) :
      insert i A ∈ thinPermission G L P := by
    refine ⟨allowed.2, fun n bad => ?_⟩
    by_cases before : n ≤ i
    · have eq : insert i A ∩ Set.Iio n = A ∩ Set.Iio n := by
        apply Set.Subset.antisymm
        · rintro j ⟨h | h, hj⟩
          · exact (before.not_gt (h ▸ hj)).elim
          · exact ⟨h, hj⟩
        · exact fun _ h => ⟨Set.mem_insert_of_mem _ h.1, h.2⟩
      rw [eq] at bad
      obtain ⟨sep, pool⟩ := ha.2 n bad
      constructor
      · intro j hj h h'
        rcases h with eq | old <;> rcases h' with eq' | old'
        · omega
        · have := hm _ old'
          omega
        · have := hm _ old
          omega
        · exact sep j hj old old'
      · intro j hj h
        rcases h with eq | old
        · exact eq.symm ▸ allowed.1
        · exact pool j hj old
    · have miss (j : ℕ) (hj : n ≤ j) : j ∉ insert i A := by
        rintro (eq | old)
        · omega
        · have := hm _ old
          omega
      exact ⟨fun j hj h => (miss j hj h).elim, fun j hj h => (miss j hj h).elim⟩
  constructor
  · intro n
    obtain ⟨i, hi, allowed⟩ := weak (max n (m+2))
    exact ⟨i, (le_max_left _ _).trans hi, add _ ((le_max_right _ _).trans hi) allowed⟩
  · intro hs
    obtain ⟨n, hn⟩ := all hs
    exact ⟨max n (m+2), fun i hi => add i ((le_max_right _ _).trans hi)
      (hn _ ((le_max_left _ _).trans hi))⟩

/-- All extensions of an old nonface are subject to the same restriction
from one fixed cutoff, independent of the extending support. -/
private theorem restriction_after_departure
    (dl : ∀ A ∈ L, ∀ B : Set ℕ, B ⊆ A → B ∈ L) (sub : K ⊆ thinPermission G L P)
    {A : Set ℕ} (fin : A.Finite) (bad : A ∉ L) :
    ∃ n : ℕ, ∀ B ∈ K, A ⊆ B →
      (∀ i ≥ n, i ∈ B → i+1 ∉ B) ∧
      (∀ i ≥ n, i ∈ B → i ∈ P) := by
  obtain ⟨m, hm⟩ := fin.exists_le
  refine ⟨m+1, fun B hb inc => (sub hb).2 _ (fun h => bad (dl _ h _ ?_))⟩
  exact fun i hi => ⟨inc hi, Nat.lt_succ_of_le (hm _ hi)⟩

private theorem exists_thin_inverse (hS : S.Infinite) (hp : TracePresentation S L)
    (sub : L ⊆ G) (down : ∀ A ∈ G, ∀ B : Set ℕ, B ⊆ A → B ∈ G)
    (g : ℕ → ℕ) (strong : Prop)
    (grow : ∀ A ∈ G, A.Finite → (∀ n : ℕ, ∃ i ≥ n, i ∈ P ∧ insert i A ∈ G) ∧
      (strong → ∃ d : ℕ, ∀ i ≥ d, i ∈ P ∧ insert i A ∈ G)) :
    ∃ K, TracePresentation S K ∧ K ⊆ G ∧ WindowAgreement L K g ∧ cbOmega K = L ∧
      (strong → strongOmega K = L) ∧ (Pᶜ.Infinite → strongOmega K = strongOmega L) ∧
      tailLinks K = tailLinks L ∧ largeLimits K = closure (maximalPatterns L) := by
  have dl := ((tracePresentation_iff _ _).mp hp).2.2.1
  have incl : L ⊆ thinPermission G L P := fun _ h =>
    ⟨sub h, fun _ bad => (bad (dl _ h _ Set.inter_subset_left)).elim⟩
  obtain ⟨K, hk, thin, agree, cb, sd, lim⟩ := exists_selective_inverse (strong := strong)
    hS hp incl (thinPermission_down down dl) (thinPermission_grow grow) g
  have old : L ⊆ K := by
    rw [← cb]
    exact Set.iInter_subset (fun n => appendDerivative^[n] K) 0
  have fin := ((tracePresentation_iff _ _).mp hk).2.1
  refine ⟨K, hk, fun _ h => (thin h).1, agree, cb, sd, ?_, ?_, lim⟩
  · intro omitted
    apply strongOmega_eq_of_pool hk old omitted
    intro A h bad
    obtain ⟨d, hd⟩ := restriction_after_departure dl thin (fin _ h) bad
    exact ⟨d, fun i hi ext =>
      (hd _ ext (Set.subset_insert i A)).2 i hi (Set.mem_insert _ _)⟩
  · apply tailLinks_eq_of_pair (p := id) (q := Nat.succ) old
      (fun i => ⟨le_rfl, Nat.le_succ i⟩)
    intro A h bad
    obtain ⟨d, hd⟩ := restriction_after_departure dl thin (fin _ h) bad
    refine ⟨d, fun i hi ext => ?_⟩
    have inc : A ⊆ insert i (insert (i+1) A) :=
      (Set.subset_insert _ _).trans (Set.subset_insert _ _)
    exact (hd _ ext inc).1 i hi (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

/-- Prescribe the ordinary ω-derivative, leaving the strong ω-derivative
and uniform tail links of the starting family unchanged. -/
theorem exists_thin_cb_inverse (hS : S.Infinite) (hp : TracePresentation S L)
    (sub : L ⊆ G) (down : ∀ A ∈ G, ∀ B : Set ℕ, B ⊆ A → B ∈ G)
    (grow : ∀ A ∈ G, A.Finite → ∀ n : ℕ, ∃ i ≥ n, insert i A ∈ G) (g : ℕ → ℕ) :
    ∃ K, TracePresentation S K ∧ K ⊆ G ∧ WindowAgreement L K g ∧ cbOmega K = L ∧
      strongOmega K = strongOmega L ∧ tailLinks K = tailLinks L ∧
      largeLimits K = closure (maximalPatterns L) := by
  obtain ⟨P, inf, keep⟩ := exists_coinfinite_insertion_pool grow
  obtain ⟨K, hk, inside, agree, cb, _, sd, tl, lim⟩ :=
    exists_thin_inverse (P := P) hS hp sub down g False
      (fun A ha hf => ⟨keep A ha hf, fun h => h.elim⟩)
  exact ⟨K, hk, inside, agree, cb, sd inf, tl, lim⟩

/-- Prescribe both derivative limits without changing the uniform
tail links of the starting family. -/
theorem exists_thin_strong_inverse (hS : S.Infinite) (hp : TracePresentation S L)
    (sub : L ⊆ G) (down : ∀ A ∈ G, ∀ B : Set ℕ, B ⊆ A → B ∈ G)
    (grow : ∀ A ∈ G, A.Finite → ∃ n : ℕ, ∀ i ≥ n, insert i A ∈ G) (g : ℕ → ℕ) :
    ∃ K, TracePresentation S K ∧ K ⊆ G ∧ WindowAgreement L K g ∧ cbOmega K = L ∧
      strongOmega K = L ∧ tailLinks K = tailLinks L ∧
      largeLimits K = closure (maximalPatterns L) := by
  have ext : ∀ A ∈ G, A.Finite → (∀ n : ℕ, ∃ i ≥ n, i ∈ (Set.univ : Set ℕ) ∧ insert i A ∈ G) ∧
      (True → ∃ d : ℕ, ∀ i ≥ d, i ∈ (Set.univ : Set ℕ) ∧ insert i A ∈ G) := by
    intro A ha hf
    obtain ⟨d, hd⟩ := grow A ha hf
    exact ⟨fun n => ⟨max d n, le_max_right _ _, Set.mem_univ _, hd _ (le_max_left _ _)⟩,
      fun _ => ⟨d, fun i hi => ⟨Set.mem_univ _, hd i hi⟩⟩⟩
  obtain ⟨K, hk, inside, agree, cb, sd, _, tl, lim⟩ :=
    exists_thin_inverse hS hp sub down g True ext
  exact ⟨K, hk, inside, agree, cb, sd trivial, tl, lim⟩

end InfiniteFamilies
