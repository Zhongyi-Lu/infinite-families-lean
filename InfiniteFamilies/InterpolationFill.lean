import InfiniteFamilies.InterpolationLayer
import InfiniteFamilies.LimitPresentation
import InfiniteFamilies.DerivativeUnion

/-!
Fill all tests shorter than the requested cost after a designated deletion
at each of finitely many budgets. A single bound works for every window,
every protected hypergraph, and every choice of the infinite padding set.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {K : Set (Set ℕ)} {u : ℕ → ℕ}

/-- No new face uses more than M labels or as many as p labels outside the
window and the padding set. These are the two ways to protect later costs. -/
def SmallExtension (K L : Set (Set ℕ)) (M p d : ℕ) (P : Set ℕ) : Prop :=
  ∀ a ∈ L, a ∉ K → a.ncard ≤ M ∧
    ∃ t : Finset ℕ, t.card < p ∧ ∀ i ∈ a, d ≤ i → i ∈ P ∨ i ∈ t

/-- Preserve the edges E while filling every short test avoiding D r.
The size bound is fixed before the window and deletion witnesses. -/
theorem exists_interpolation_fill (hS : S.Infinite) (hp : TracePresentation S K)
    (hu : Monotone u) (pos : ∀ i, 0 < u i) (n : ℕ) :
    ∃ M : ℕ, ∀ (d : ℕ) (E : Finset (Finset ℕ)) (D : ℕ → Finset ℕ) (P : Set ℕ),
      P.Infinite →
      (∀ e ∈ E, (e : Set ℕ) ∉ K ∧ ∀ i ∈ e, i < d) →
      (∀ r ≤ n, ∀ e ∈ E, e.card < u r → ¬ Disjoint e (D r)) →
      ∃ L, TracePresentation S L ∧ K ⊆ L ∧ SmallExtension K L M (u n) d P ∧
        (∀ e ∈ E, (e : Set ℕ) ∉ L) ∧
        ∀ r ≤ n, ∀ t : Finset ℕ, t.card < u r → Disjoint t (D r) → (t : Set ℕ) ∈ L := by
  classical
  choose m layer using fun r => exists_interpolation_layer hS (u r - 1)
  refine ⟨(Finset.range (n+1)).sup m, fun d E D P inf old hit => ?_⟩
  let prefixes (r : ℕ) := {F : Finset ℕ | F ⊆ Finset.range d ∧
    F.card < u r ∧ Disjoint F (D r)}
  have fin (r : ℕ) : (prefixes r).Finite :=
    ((Finset.range d).powerset.finite_toSet).subset fun _ h => Finset.mem_powerset.mpr h.1
  choose! Y closed valid cover using fun r (F : Finset ℕ) (hf : F ∈ prefixes r) =>
    layer r P inf d F (Nat.le_sub_one_of_lt hf.2.1)
      (fun _ hi => Finset.mem_range.mp (hf.1 hi))
  let X := ⋃ r ∈ Set.Iic n, ⋃ F ∈ prefixes r, Y r F
  have xc : IsClosed X := (Set.finite_Iic n).isClosed_biUnion fun r _ =>
    (fin r).isClosed_biUnion (closed r)
  have xv : ∀ b ∈ X, ({i | b i = true} : Set ℕ).Finite ∧
      ({i | b i = true} : Set ℕ).ncard ∈ S := by
    intro b hb
    obtain ⟨r, _, hb⟩ := Set.mem_iUnion₂.mp hb
    obtain ⟨F, hf, hb⟩ := Set.mem_iUnion₂.mp hb
    have h := valid r F hf b hb
    exact ⟨h.1, h.2.2.1⟩
  have fill (r : ℕ) (hr : r ≤ n) (t : Finset ℕ) (ht : t.card < u r)
      (hdis : Disjoint t (D r)) : (t : Set ℕ) ∈ layerDown X := by
    let F := t ∩ Finset.range d
    have sub : F ⊆ t := Finset.inter_subset_left
    have hf : F ∈ prefixes r := ⟨Finset.inter_subset_right,
      (Finset.card_le_card sub).trans_lt ht, hdis.mono_left sub⟩
    obtain ⟨b, hb, inc⟩ := cover r F hf t (Nat.le_sub_one_of_lt ht)
      (fun i hi h => Finset.mem_inter.mpr ⟨hi, Finset.mem_range.mpr h⟩)
    exact ⟨b, Set.mem_iUnion₂.mpr ⟨r, hr, Set.mem_iUnion₂.mpr ⟨F, hf, hb⟩⟩, inc⟩
  obtain ⟨b, hb, _⟩ := fill n le_rfl ∅ (by simpa using pos n) (by simp)
  have gen := (largeLimits_layerDown_subset hS ⟨b, hb⟩ xc xv).1
  refine ⟨K ∪ layerDown X, hp.union gen, Set.subset_union_left, ?_, ?_,
    fun r hr t ht dis => Or.inr (fill r hr t ht dis)⟩
  · intro a ha notOld
    obtain ⟨c, hc, sub⟩ := ha.resolve_left notOld
    obtain ⟨r, hr, hc⟩ := Set.mem_iUnion₂.mp hc
    obtain ⟨F, hf, hc⟩ := Set.mem_iUnion₂.mp hc
    obtain ⟨finite, size, _, _, t, ht, late⟩ := valid r F hf c hc
    have lt : t.card < u r := by have := pos r; omega
    exact ⟨(Set.ncard_le_ncard sub finite).trans (size.trans
      (Finset.le_sup (f := m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))),
      t, lt.trans_le (hu hr), fun i hi h => late i h (sub hi)⟩
  · intro e he mem
    obtain ⟨c, hc, sub⟩ := mem.resolve_left (old e he).1
    obtain ⟨r, hr, hc⟩ := Set.mem_iUnion₂.mp hc
    obtain ⟨F, hf, hc⟩ := Set.mem_iUnion₂.mp hc
    have inside : e ⊆ F := fun i hi =>
      (valid r F hf c hc).2.2.2.1 i ((old e he).2 i hi) (sub hi)
    exact hit r hr e he ((Finset.card_le_card inside).trans_lt hf.2.1)
      (hf.2.2.mono_left inside)

end InfiniteFamilies
