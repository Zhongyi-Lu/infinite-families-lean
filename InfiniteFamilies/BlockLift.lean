import InfiniteFamilies.Copies
import InfiniteFamilies.Spectrum

/-!
Lift a core with intersection sizes divisible by `d` to an almost disjoint family.
Each noncentral point receives `d` separate copies of its off-center prefixes.
The distinguished member keeps every trace and every intersection size.
-/

namespace InfiniteFamilies

open Topology

private theorem copies_none (d : ℕ) : copies d ∅ = ∅ := by
  induction d with
  | zero => rfl
  | succ d ih => simp [copies, ih, pack]

private theorem first_copy {d : ℕ} (hd : 0 < d) (s : Set ℕ) (i : ℕ) :
    firstTag i ∈ copies d s ↔ i ∈ s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact mem_first s (copies n s) i

/-- Preserve the prescribed traces on a member realizing all multiples of `d`. -/
theorem lift_block_core {d : ℕ} (hd : 0 < d) (T C : Branch → Set ℕ) (a : ℕ ↪ ℕ) (z : Branch)
    (hz : z 0 = false) (hc : ∀ i, IsClopen {x | i ∈ C x})
    (hcenter : C z = Set.range a)
    (htr : ∀ y : Branch, y 0 ≠ false → ∀ i, a i ∈ C y ↔ i ∈ T (fun j => y (j+1)))
    (hp : ∀ x y, x ≠ y → (C x ∩ C y).Finite ∧ d ∣ (C x ∩ C y).ncard)
    (hs : ∀ n : ℕ, ∃ y, z ≠ y ∧ (C z ∩ C y).ncard = d * n) :
    ∃ (F : Branch → Set ℕ) (e : ℕ ↪ ℕ), IsFamily Set.univ F ∧ IsClosedEmbedding (code F) ∧
      spectrum F = Set.range (fun n : ℕ => d * n) ∧ F z = Set.range e ∧
      (∀ y : Branch, y 0 ≠ false → ∀ i, e i ∈ F y ↔ i ∈ T (fun j => y (j+1))) ∧
      (∀ x, x ≠ z → ∀ D : Finset ℕ, ∃ i ∈ F x, i ∉ D ∧ ∀ y, i ∈ F y → x 0 = y 0) ∧
      ∀ D k, PositiveCover F {x | x 0 = false} D k ↔ ∃ t : Finset ℕ, t.card ≤ k ∧
        (∀ i ∈ t, e i ∉ D) ∧ ∀ b, ¬ (t : Set ℕ) ⊆ T b := by
  let F (x : Branch) := pack (C x) (copies d (offPath z x))
  let e := a.trans firstTag
  have hzF : F z = Set.range e := by
    simp [F, pack, offPath, hcenter, e, Set.range_comp, copies_none]
  have hcont : Continuous (code F) := (continuous_code_iff F).mpr
    (tests_pack hc (tests_copies d (offPath_clopen z)))
  have pair (x y : Branch) (hne : x ≠ y) : (F x ∩ F y).Finite ∧
      (F x ∩ F y).ncard = (C x ∩ C y).ncard +
        d * (offPath z x ∩ offPath z y).ncard := by
    have hfin : (offPath z x ∩ offPath z y).Finite :=
      (path_finite_inter treeIndex hne).subset fun _ h => ⟨h.1.1, h.2.1⟩
    have hff := copies_finite d hfin
    have hcard := copies_card d hfin
    unfold F
    rw [pack_inter, copies_inter, ← hcard]
    exact ⟨pack_finite (hp x y hne).1 hff, pack_card (hp x y hne).1 hff⟩
  have fam : IsFamily Set.univ F := by
    refine ⟨fun _ => Set.subset_univ _, fun x => ?_, fun x y hne => (pair x y hne).1⟩
    by_cases h : x = z
    · rw [h, hzF]
      exact Set.infinite_range_of_injective e.injective
    · have sub : (secondTag '' (firstTag '' offPath z x)) ⊆ F x := by
        rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact (mem_second _ _ _).mpr ((first_copy hd _ _).mpr hi)
      exact (((offPath_infinite h).image firstTag.injective.injOn).image secondTag.injective.injOn).mono sub
  have extra : ∀ x, x ≠ z → ∀ D : Finset ℕ, ∃ i ∈ F x, i ∉ D ∧ ∀ y, i ∈ F y → x 0 = y 0 := by
    intro x hx D
    have hinf := ((offPath_infinite hx).image firstTag.injective.injOn).image secondTag.injective.injOn
    obtain ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, hD⟩ := hinf.exists_notMem_finset D
    exact ⟨secondTag (firstTag i), (mem_second _ _ _).mpr ((first_copy hd _ _).mpr hi), hD,
      fun _ hy => offPath_side hi ((first_copy hd _ _).mp ((mem_second _ _ _).mp hy))⟩
  have htrace (y : Branch) (hy : y 0 ≠ false) (i : ℕ) :
      e i ∈ F y ↔ i ∈ T (fun j => y (j+1)) := (mem_first _ _ _).trans (htr y hy i)
  refine ⟨F, e, fam, fam.closedEmbedding_iff.mpr ((continuous_code_iff F).mp hcont),
    ?_, hzF, htrace, extra, positiveCover_of_center T F e z hz hcont hzF htrace extra⟩
  · ext m
    constructor
    · rintro ⟨x, y, hne, _, rfl⟩
      obtain ⟨n, hn⟩ := (hp x y hne).2
      refine ⟨n + (offPath z x ∩ offPath z y).ncard, ?_⟩
      simp only [(pair x y hne).2, hn, Nat.mul_add]
    · rintro ⟨n, rfl⟩
      obtain ⟨y, hne, hcard⟩ := hs n
      refine ⟨z, y, hne, (pair z y hne).1, ?_⟩
      rw [(pair z y hne).2, hcard]
      simp [offPath]

end InfiniteFamilies
