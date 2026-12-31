import InfiniteFamilies.Cylinders
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-! Finite levels of the binary tree and the clopen algebra of its branch space. -/

namespace InfiniteFamilies

open TopologicalSpace

/-- The first `n` bits, retaining the length in the type of the word. -/
def levelWord (n : ℕ) (x : Branch) : Fin n → Bool := fun i => x i.val

theorem continuous_levelWord (n : ℕ) : Continuous (levelWord n) :=
  continuous_pi fun i => continuous_apply i.val

@[simp] theorem mem_cylinder_ofFn {x : Branch} {n : ℕ} {w : Fin n → Bool} :
    x ∈ cylinder (List.ofFn w) ↔ levelWord n x = w := by
  rw [mem_cylinder_iff, List.length_ofFn]
  exact List.ofFn_inj

theorem levelWord_surjective (n : ℕ) : Function.Surjective (levelWord n) := by
  intro w
  obtain ⟨x, hx⟩ := cylinder_nonempty (List.ofFn w)
  exact ⟨x, mem_cylinder_ofFn.mp hx⟩

theorem levelWord_eq_iff {x y : Branch} {n : ℕ} :
    levelWord n x = levelWord n y ↔ ∀ i < n, x i = y i :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.val i.isLt⟩

/-- A set of words specifies a clopen set of branches by inverse image. -/
def levelHom (n : ℕ) : BoundedLatticeHom (Set (Fin n → Bool)) (Clopens Branch) where
  toFun S := ⟨levelWord n ⁻¹' S, (isClopen_discrete S).preimage (continuous_levelWord n)⟩
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

@[simp] theorem mem_levelHom {n : ℕ} {S : Set (Fin n → Bool)} {x : Branch} :
    x ∈ levelHom n S ↔ levelWord n x ∈ S := Iff.rfl

theorem levelHom_compl (n : ℕ) (S : Set (Fin n → Bool)) :
    levelHom n Sᶜ = (levelHom n S)ᶜ := rfl

@[simp] theorem levelHom_le_iff {n : ℕ} {S T : Set (Fin n → Bool)} :
    levelHom n S ≤ levelHom n T ↔ S ⊆ T :=
  (levelWord_surjective n).preimage_subset_preimage_iff

theorem levelHom_injective (n : ℕ) : Function.Injective (levelHom n) := by
  intro S T h
  exact Set.Subset.antisymm (levelHom_le_iff.mp h.le) (levelHom_le_iff.mp h.ge)

/-- At depth zero there is one word and hence exactly two possible pullbacks. -/
theorem levelHom_zero_eq_bot_or_top (S : Set (Fin 0 → Bool)) :
    levelHom 0 S = ⊥ ∨ levelHom 0 S = ⊤ := by
  rcases S.eq_empty_or_nonempty with h | ⟨w, hw⟩
  · exact Or.inl (by rw [h]; rfl)
  · have h : S = Set.univ := Set.eq_univ_of_forall fun v => (Subsingleton.elim w v) ▸ hw
    exact Or.inr (by rw [h]; rfl)

/-- A branch in `U` and one outside `U` cannot agree to arbitrary depth.
Compactness supplies a single depth for all such pairs simultaneously. -/
theorem exists_uniform_depth (U : Clopens Branch) :
    ∃ n : ℕ, ∀ x y : Branch, levelWord n x = levelWord n y → (x ∈ U ↔ y ∈ U) := by
  let E (n : ℕ) : Set (Branch × Branch) := {p | levelWord n p.1 = levelWord n p.2}
  have closed (n : ℕ) : IsClosed (E n) :=
    isClosed_eq ((continuous_levelWord n).comp continuous_fst)
      ((continuous_levelWord n).comp continuous_snd)
  have anti : Antitone E := by
    intro m n h p hp
    exact levelWord_eq_iff.mpr fun i hi => levelWord_eq_iff.mp hp i (hi.trans_le h)
  have sep : Disjoint ((U : Set Branch) ×ˢ (U : Set Branch)ᶜ) (⋂ n, E n) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx, hy⟩ he
    have hxy : x = y := funext fun i =>
      levelWord_eq_iff.mp (Set.mem_iInter.mp he (i + 1)) i (Nat.lt_succ_self i)
    exact hy (hxy ▸ hx)
  have compact := U.isClosed.isCompact.prod U.isOpen.isClosed_compl.isCompact
  obtain ⟨n, hn⟩ := compact.elim_directed_family_closed E closed sep anti.directed_ge
  have transfer (x y : Branch) (h : levelWord n x = levelWord n y) (hx : x ∈ U) : y ∈ U := by
    by_contra hy
    exact (Set.disjoint_left.mp hn) (a := (x, y)) ⟨hx, hy⟩ h
  exact ⟨n, fun x y h => ⟨transfer x y h, transfer y x h.symm⟩⟩

/-- Every clopen belongs to the image of some finite level. -/
theorem exists_levelHom (U : Clopens Branch) :
    ∃ n : ℕ, ∃ S : Set (Fin n → Bool), levelHom n S = U := by
  obtain ⟨n, hn⟩ := exists_uniform_depth U
  refine ⟨n, levelWord n '' (U : Set Branch), SetLike.ext fun x => ?_⟩
  rw [mem_levelHom]
  exact ⟨fun ⟨y, hy, h⟩ => (hn y x h).mp hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem levelHom_singleton {n : ℕ} (w : Fin n → Bool) :
    levelHom n {w} = cone (List.ofFn w) := by
  apply Clopens.ext
  ext x
  exact mem_cylinder_ofFn.symm

/-- A finite-level pullback is exactly the union of the selected word cylinders. -/
theorem levelHom_eq_union {n : ℕ} (S : Set (Fin n → Bool)) :
    (levelHom n S : Set Branch) = ⋃ w ∈ S, cylinder (List.ofFn w) := by
  ext x
  simp

theorem levelHom_eq_sup {n : ℕ} (S : Finset (Fin n → Bool)) :
    levelHom n (S : Set (Fin n → Bool)) = S.sup (fun w => cone (List.ofFn w)) := by
  apply Clopens.ext
  rw [levelHom_eq_union, Clopens.coe_finset_sup]
  rfl

/-- Characterization by finite unions of cylinders, all of the same length. -/
theorem isClopen_iff_exists_level_union (U : Set Branch) :
    IsClopen U ↔ ∃ n : ℕ, ∃ S : Finset (Fin n → Bool),
      U = ⋃ w ∈ S, cylinder (List.ofFn w) := by
  classical
  constructor
  · intro hU
    obtain ⟨n, S, hS⟩ := exists_levelHom ⟨U, hU⟩
    refine ⟨n, S.toFinset, ?_⟩
    have h := levelHom_eq_union S
    rw [hS] at h
    simpa using h
  · rintro ⟨n, S, rfl⟩
    simpa [levelHom_eq_union] using (levelHom n (S : Set (Fin n → Bool))).isClopen

end InfiniteFamilies
