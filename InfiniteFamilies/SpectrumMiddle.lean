import InfiniteFamilies.SharpExample
import InfiniteFamilies.DerivativeUnion
import InfiniteFamilies.TailBudgetBasic

/-!
A prescribed cost curve with a nontrivial intermediate level supports
a bounded star at a missing vertex. The old generators still control the
closure above the fixed cutoff.
-/

namespace InfiniteFamilies
open scoped Classical

namespace MiddleBudget

private def box (A : Set ℕ) (n : ℕ) : Set (Set ℕ) :=
  {s | s.Finite ∧ s.ncard ≤ n ∧ s ⊆ A}

private theorem box_presentation (A : Set ℕ) (n : ℕ) :
    TracePresentation Set.univ (box A n) := by
  refine (tracePresentation_iff _ _).mpr
    ⟨⟨Set.finite_empty, by simp, Set.empty_subset _⟩, fun _ h => h.1, ?_, ?_,
      fun _ _ => Set.mem_univ _⟩
  · exact fun _ h _ sub => ⟨h.1.subset sub, (Set.ncard_le_ncard sub h.1).trans h.2.1,
      sub.trans h.2.2⟩
  apply isClosed_of_closure_subset
  intro b hb
  have extend (s : Set ℕ) (fin : s.Finite) (sub : s ⊆ {i | b i = true}) :
      s.ncard ≤ n ∧ s ⊆ A := by
    obtain ⟨c,⟨fc,sc,inc⟩,agree⟩ := closure_iff_finite_agreement.mp hb s fin
    have le : s ⊆ {i | c i = true} := fun i hi => (agree i hi).trans (sub hi)
    exact ⟨(Set.ncard_le_ncard le fc).trans sc,le.trans inc⟩
  have fin : ({i | b i = true} : Set ℕ).Finite := by
    by_contra inf
    obtain ⟨t,sub,card⟩ := Set.Infinite.exists_subset_card_eq inf (n+1)
    have bound := (extend _ t.finite_toSet sub).1
    rw [Set.ncard_coe_finset,card] at bound
    exact (Nat.not_succ_le_self _) bound
  exact ⟨fin,extend _ fin Set.Subset.rfl⟩

private theorem box_finset {t : Finset ℕ} {A : Set ℕ} {n : ℕ} :
    (t : Set ℕ) ∈ box A n ↔ t.card ≤ n ∧ (t : Set ℕ) ⊆ A := by
  simp only [box,Set.mem_ofPred_eq,t.finite_toSet,true_and,Set.ncard_coe_finset]

private theorem deletion {B : Set (Set ℕ)} {u : ℕ → ℕ} {r k : ℕ}
    (law : BudgetMatches (failureEdges B) u) (large : k < u r) :
    ∃ D : Finset ℕ, D.card ≤ r ∧ ∀ t : Finset ℕ, t.card ≤ k →
      Disjoint t D → (t : Set ℕ) ∈ B := by
  have h : ¬ ∀ D : Finset ℕ, D.card ≤ r → ¬ Hits (failureEdges B k) D :=
    fun h => large.not_ge ((law _ _).mp h)
  push Not at h
  obtain ⟨D,hd,hit⟩ := h
  exact ⟨D,hd,fun t size dis => by
    by_contra bad
    exact (not_hits_minimalEdges_iff.mpr ⟨t,size,dis,bad⟩) hit⟩

private theorem split_pool (F : Finset ℕ) :
    ∃ U : Set ℕ, U.Infinite ∧ Uᶜ.Infinite ∧ ∀ i ∈ U, i ∉ F := by
  let E := Set.range (fun i : ℕ => 2*i)
  let O := Set.range (fun i : ℕ => 2*i+1)
  have ev : E.Infinite := Set.infinite_range_of_injective (by intro i j h; dsimp at h; omega)
  have od : O.Infinite := Set.infinite_range_of_injective (by intro i j h; dsimp at h; omega)
  refine ⟨E \ (F : Set ℕ),ev.sdiff F.finite_toSet,od.mono ?_,fun _ h => h.2⟩
  rintro _ ⟨i,rfl⟩ h
  obtain ⟨j,e⟩ := h.1
  change 2*j = 2*i+1 at e
  omega

end MiddleBudget

open MiddleBudget

/-- Prescribe the whole budget and the spectrum above the cutoff, while
keeping a full star of depth d at a vertex on which all faces are short. -/
theorem exists_middle_spectrum_example {S : Set ℕ} {v : ℕ → ℕ} {d : ℕ}
    (hS : S.Infinite) (hv : Monotone v) (pos : ∀ i, 0 < v i)
    (hi : ∃ r, d+1 < v r) (mid : ∃ r, 2 ≤ v r ∧ v r ≤ d+1) :
    ∃ K, TracePresentation Set.univ K ∧ BudgetMatches (failureEdges K) v ∧
      (∀ b ∈ closure (largeMaximalPatterns K (d+1)), ({i | b i = true} : Set ℕ).ncard ∈ S) ∧
      ∃ x : ℕ, (∀ s ∈ K, x ∈ s → s.ncard ≤ d) ∧ ∃ U : Set ℕ, U.Infinite ∧
        ∀ t : Finset ℕ, (t : Set ℕ) ⊆ U → t.card ≤ d-1 → (↑(insert x t) : Set ℕ) ∈ K := by
  have some : ∃ r, 2 ≤ v r := by obtain ⟨r,h,_⟩ := mid; exact ⟨r,h⟩
  let m := Nat.find some
  have two : 2 ≤ v m := Nat.find_spec some
  have low : v m ≤ d+1 := by
    obtain ⟨r,h,le⟩ := mid
    exact (hv (Nat.find_min' some h)).trans le
  let u (r : ℕ) := if r ≤ m then 1 else v r
  have um : Monotone u := by
    intro i j h
    have := pos j
    have := hv h
    unfold u
    split_ifs <;> omega
  have up (r : ℕ) : 0 < u r := by unfold u; split <;> simp [pos]
  obtain ⟨B,pres,law,_⟩ := exists_sharp_example hS um up
  obtain ⟨empty,_,down,_,sizes⟩ := (tracePresentation_iff _ _).mp pres
  -- At the first budget with cost at least two, restore a missing vertex.
  obtain ⟨D,cardD,short⟩ := deletion (r := m+1) (k := v m - 1) law (by
    rw [show u (m+1) = v (m+1) from ite_eq_right (Nat.not_succ_le_self _)]
    exact (Nat.sub_lt (pos m) Nat.one_pos).trans_le (hv (Nat.le_succ m)))
  obtain ⟨t,sz,_,bad⟩ := not_hits_minimalEdges_iff.mp
    ((law m 1).mpr (by simp [u]) ∅ (by simp))
  have non : t.Nonempty := Finset.ne_empty_iff_nonempty.mp fun e => bad (by simpa [e] using empty)
  obtain ⟨x,eq⟩ := Finset.card_eq_one.mp (le_antisymm sz (Finset.card_pos.mpr non))
  rw [eq,Finset.coe_singleton] at bad
  have absent (s : Set ℕ) (hs : s ∈ B) : x ∉ s :=
    fun hit => bad (down s hs _ (Set.singleton_subset_iff.mpr hit))
  have mark : x ∈ D := by
    by_contra out
    apply bad
    rw [← Finset.coe_singleton]
    exact short _ (by simp; omega) (Finset.disjoint_singleton_left.mpr out)
  -- Choose a coinfinite pool where all d-element tests are old faces.
  obtain ⟨q,hq⟩ := hi
  have gt : m < q := lt_of_not_ge fun le => hq.not_ge ((hv le).trans low)
  obtain ⟨F,_,long⟩ := deletion (r := q) (k := d) law (by
    rw [show u q = v q from ite_eq_right gt.not_ge]
    omega)
  obtain ⟨U,inf,coin,free⟩ := split_pool F
  let A := ((D.erase x : Finset ℕ) : Set ℕ)ᶜ
  let W := insert x U
  let K := (B ∪ box A (v m - 1)) ∪ box W d
  have pk : TracePresentation Set.univ K :=
    (pres.univ.union (box_presentation _ _)).union (box_presentation _ _)
  have sub : B ⊆ K := fun _ h => Or.inl (Or.inl h)
  have bound (s) (h : s ∈ K) (no : s ∉ B) : s.ncard ≤ d := by
    rcases h with (h|h)|h
    · exact (no h).elim
    · exact h.2.1.trans (by omega)
    exact h.2.1
  -- The new faces are all incident to x, even after taking subfaces.
  have old (t : Finset ℕ) (out : x ∉ t) (ht : (t : Set ℕ) ∈ K) : (t : Set ℕ) ∈ B := by
    rcases ht with (h|h)|h
    · exact h
    · obtain ⟨le,inc⟩ := box_finset.mp h
      exact short t le (Finset.disjoint_left.mpr fun i hit mem =>
        inc hit (Finset.mem_erase.mpr ⟨fun e => out (e ▸ hit),mem⟩))
    obtain ⟨le,inc⟩ := box_finset.mp h
    refine long t le (Finset.disjoint_left.mpr fun i hit => free i ?_)
    exact (Set.mem_insert_iff.mp (inc hit)).resolve_left (fun e => out (e ▸ hit))
  have star : ∀ t : Finset ℕ, (t : Set ℕ) ⊆ U → t.card ≤ d-1 →
      (↑(insert x t) : Set ℕ) ∈ K := by
    intro t inc le
    refine Or.inr (box_finset.mpr ⟨(Finset.card_insert_le _ _).trans (by omega),?_⟩)
    rw [Finset.coe_insert]
    exact Set.insert_subset_insert inc
  have allowed : ∀ b ∈ closure (largeMaximalPatterns K (d+1)),
      ({i | b i = true} : Set ℕ).ncard ∈ S := by
    have incl : largeMaximalPatterns K (d+1) ⊆ maximalPatterns B := by
      rintro b ⟨⟨h,maximal⟩,big⟩
      exact ⟨by_contra fun no => big.not_gt (Nat.lt_succ_of_le (bound _ h no)),
        fun s hs => maximal _ (sub hs)⟩
    exact fun b hb => sizes b (closure_mono incl hb)
  refine ⟨K,pk,?_,allowed,x,fun s h hit => bound s h (fun hs => absent s hs hit),U,inf,star⟩
  intro r n
  constructor
  · intro test
    by_cases eqr : r = m
    · subst r
      by_contra! small
      have card : (D.erase x).card ≤ m := by rw [Finset.card_erase_of_mem mark]; omega
      obtain ⟨a,le,dis,no⟩ := not_hits_minimalEdges_iff.mp (test _ card)
      exact no (Or.inl (Or.inr (box_finset.mpr
        ⟨by omega, fun _ h => Finset.disjoint_left.mp dis h⟩)))
    have same : v r = u r := by
      unfold u
      split
      next h =>
        have l : r < m := lt_of_le_of_ne h eqr
        have lt : ¬ 2 ≤ v r := Nat.find_min some l
        have := pos r
        omega
      next => rfl
    rw [same]
    apply (law r n).mp
    intro E le
    obtain ⟨a,sa,dis,no⟩ := not_hits_minimalEdges_iff.mp (test E le)
    exact not_hits_minimalEdges_iff.mpr ⟨a,sa,dis,fun h => no (sub h)⟩
  intro le E card
  apply not_hits_minimalEdges_iff.mpr
  -- Below m we can ask the original budget to delete x as well.
  by_cases lt : r < m
  · have boundE : (insert x E).card ≤ m := (Finset.card_insert_le _ _).trans (by omega)
    obtain ⟨a,sa,dis,no⟩ := not_hits_minimalEdges_iff.mp
      ((law m 1).mpr (by simp [u]) _ boundE)
    obtain ⟨out,freeE⟩ := Finset.disjoint_insert_right.mp dis
    exact ⟨a,sa.trans ((pos r).trans_le le),freeE,fun h => no (old a out h)⟩
  -- If x is already deleted every surviving old nonface still works.
  by_cases mem : x ∈ E
  · have uv : u r ≤ v r := by unfold u; split; exact pos r; exact le_rfl
    obtain ⟨a,sa,dis,no⟩ := not_hits_minimalEdges_iff.mp ((law r n).mpr (uv.trans le) E card)
    exact ⟨a,sa,dis,fun h => no (old a (Finset.disjoint_right.mp dis mem) h)⟩
  -- A test through x and v(m)-1 points outside U remains a nonface.
  obtain ⟨a,ha,sca⟩ := (coin.sdiff (insert x E).finite_toSet).exists_subset_card_eq (v m - 1)
  have dis : Disjoint a (insert x E) := Finset.disjoint_left.mpr fun _ h => (ha h).2
  obtain ⟨out,freeE⟩ := Finset.disjoint_insert_right.mp dis
  have cardA : (insert x a).card = v m := by
    rw [Finset.card_insert_of_notMem out,sca]
    omega
  refine ⟨insert x a,cardA.le.trans ((hv (le_of_not_gt lt)).trans le),
    Finset.disjoint_insert_left.mpr ⟨mem,freeE⟩,?_⟩
  rintro ((h|h)|h)
  · exact absent _ h (Finset.mem_insert_self _ _)
  · have := (box_finset.mp h).1
    omega
  obtain ⟨i,hit⟩ := Finset.card_pos.mp (by omega : 0 < a.card)
  exact (ha hit).1 ((Set.mem_insert_iff.mp ((box_finset.mp h).2
    (Finset.mem_insert_of_mem hit))).resolve_left (fun e => out (e ▸ hit)))

end InfiniteFamilies
