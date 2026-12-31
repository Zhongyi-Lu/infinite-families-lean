import InfiniteFamilies.Levels

/-! Recovering a branch from a two-valued homomorphism on the clopen algebra. -/

namespace InfiniteFamilies

open TopologicalSpace

/-- The clopens selected by a two-valued homomorphism have a common point by compactness.
Preservation of complements then identifies the homomorphism with evaluation at that point. -/
theorem exists_clopen_point {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (h : BoundedLatticeHom (Clopens X) Prop) :
    ∃ x : X, ∀ U : Clopens X, h U ↔ x ∈ U := by
  let Chosen := {U : Clopens X // h U}
  let C (U : Chosen) : Set X := U.val
  have : Nonempty Chosen := ⟨⟨⊤, by rw [map_top]; exact True.intro⟩⟩
  have directed : Directed (· ⊇ ·) C := by
    intro U V
    have hi : h (U.val ⊓ V.val) := by rw [map_inf]; exact ⟨U.property, V.property⟩
    exact ⟨⟨_, hi⟩, Set.inter_subset_left, Set.inter_subset_right⟩
  have ne (U : Chosen) : (C U).Nonempty := by
    by_contra hu
    have hb : U.val = ⊥ := Clopens.ext (Set.not_nonempty_iff_eq_empty.mp hu)
    have hp := U.property
    rw [hb, map_bot] at hp
    exact hp
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C directed ne (fun U => U.val.isClosed.isCompact) (fun U => U.val.isClosed)
  have mem (U : Clopens X) (hu : h U) : x ∈ U := Set.mem_iInter.mp hx ⟨U, hu⟩
  refine ⟨x, fun U => ⟨mem U, ?_⟩⟩
  intro hU
  by_contra hnot
  exact mem Uᶜ (by rw [map_compl']; exact hnot) hU

variable (h : BoundedLatticeHom (Clopens Branch) Prop)

/-- The clopens of the binary tree separate distinct branches. -/
theorem existsUnique_branch :
    ∃! x : Branch, ∀ U : Clopens Branch, h U ↔ x ∈ U := by
  obtain ⟨x, hx⟩ := exists_clopen_point h
  refine ⟨x, hx, ?_⟩
  intro y hy
  funext i
  let U := levelHom (i + 1) {levelWord (i + 1) x}
  have he : levelWord (i + 1) y = levelWord (i + 1) x :=
    (hy U).mp ((hx U).mpr rfl)
  exact levelWord_eq_iff.mp he i (Nat.lt_succ_self _)

/-- Evaluation at a branch defines a two-valued homomorphism. -/
def pointHom (x : Branch) : BoundedLatticeHom (Clopens Branch) Prop where
  toFun U := x ∈ U
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

@[simp] theorem pointHom_apply (x : Branch) (U : Clopens Branch) :
    pointHom x U ↔ x ∈ U := Iff.rfl

theorem pointHom_bijective : Function.Bijective pointHom := by
  rw [Function.bijective_iff_existsUnique]
  intro f
  obtain ⟨x, hx, unique⟩ := existsUnique_branch f
  refine ⟨x, BoundedLatticeHom.ext fun U => propext (hx U).symm, ?_⟩
  intro y hy
  exact unique y (fun U => by rw [← hy]; rfl)

/-- Every depth, including depth zero, has exactly one selected word. -/
theorem existsUnique_selected_word (n : ℕ) :
    ∃! w : Fin n → Bool, h (cone (List.ofFn w)) := by
  obtain ⟨x, hx⟩ := (existsUnique_branch h).exists
  have selected (w : Fin n → Bool) : h (cone (List.ofFn w)) ↔ levelWord n x = w :=
    (hx _).trans mem_cylinder_ofFn
  exact ⟨levelWord n x, (selected _).mpr rfl, fun w hw => ((selected w).mp hw).symm⟩

/-- At any two comparable depths, the selected words agree on the shorter one. -/
theorem selected_words_compatible {m n : ℕ} (hmn : m ≤ n) {u : Fin m → Bool} {v : Fin n → Bool}
    (hu : h (cone (List.ofFn u))) (hv : h (cone (List.ofFn v))) :
    ∀ i : Fin m, u i = v (Fin.castLE hmn i) := by
  obtain ⟨x, hx⟩ := (existsUnique_branch h).exists
  have he (k : ℕ) (w : Fin k → Bool) (hw : h (cone (List.ofFn w))) : levelWord k x = w :=
    mem_cylinder_ofFn.mp ((hx _).mp hw)
  rw [← he m u hu, ← he n v hv]
  exact fun _ => rfl

end InfiniteFamilies
