import InfiniteFamilies.Branches
import Mathlib.Topology.Sets.Closeds

/-! Prefix order, the topology of binary sequences, and the clopen Boolean algebra. -/

namespace InfiniteFamilies

open TopologicalSpace

/-- Branches through a node, with no restriction after the end of the word. -/
def cylinder (s : List Bool) : Set Branch := {x | ∀ i (hi : i < s.length), x i = s[i]}

theorem mem_cylinder_iff {x : Branch} {s : List Bool} :
    x ∈ cylinder s ↔ node x s.length = s := by
  constructor
  · intro hx
    apply List.ext_getElem (length_node x s.length)
    intro i _ hi
    simpa [node] using hx i hi
  · intro h i hi
    have he := congrArg (fun t : List Bool => t[i]?) h
    simpa [node, List.getElem?_ofFn, hi] using he

/-- Incidence of paths and nodes identifies the cylinder of each label. -/
theorem label_mem_path_iff (e : List Bool ↪ ℕ) (s : List Bool) (x : Branch) :
    e s ∈ path e x ↔ x ∈ cylinder s := by
  rw [mem_cylinder_iff]
  constructor
  · rintro ⟨n, hn⟩
    have he := e.injective hn
    have hl : n = s.length := by simpa only [length_node] using congrArg List.length he
    exact hl ▸ he
  · exact fun h => ⟨s.length, congrArg e h⟩

private def extendWord (s : List Bool) (b : Bool) : Branch :=
  fun i => if h : i < s.length then s[i] else b

private theorem extend_mem (s : List Bool) (b : Bool) : extendWord s b ∈ cylinder s := by
  intro i hi
  simp [extendWord, hi]

theorem cylinder_nonempty (s : List Bool) : (cylinder s).Nonempty :=
  ⟨_, extend_mem s false⟩

/-- Recover the order on the tree solely from inclusion between its cylinders. -/
theorem cylinder_subset_iff {s t : List Bool} :
    cylinder t ⊆ cylinder s ↔ s <+: t := by
  rw [List.prefix_iff_getElem]
  constructor
  · intro h
    have ht : s.length ≤ t.length := by
      by_contra! hlt
      have hf := h (extend_mem t false) t.length hlt
      have ht := h (extend_mem t true) t.length hlt
      simpa [extendWord] using hf.trans ht.symm
    refine ⟨ht, fun i hi => ?_⟩
    exact (h (extend_mem t false) i hi).symm.trans
      (extend_mem t false i (lt_of_lt_of_le hi ht))
  · rintro ⟨hlen, h⟩ x hx i hi
    exact (hx i (lt_of_lt_of_le hi hlen)).trans (h i hi).symm

theorem cylinder_injective : Function.Injective cylinder := by
  intro s t h
  have hst := cylinder_subset_iff.mp h.ge
  have hts := cylinder_subset_iff.mp h.le
  exact hst.eq_of_length (le_antisymm hst.length_le hts.length_le)

@[simp] theorem cylinder_nil : cylinder [] = Set.univ := by
  ext x
  simp [cylinder]

theorem mem_cylinder_child {x : Branch} {s : List Bool} {b : Bool} :
    x ∈ cylinder (s ++ [b]) ↔ x ∈ cylinder s ∧ x s.length = b := by
  constructor
  · intro h
    refine ⟨cylinder_subset_iff.mpr (List.prefix_append s [b]) h, ?_⟩
    simpa using h s.length (by simp)
  · rintro ⟨hx, hb⟩ i hi
    by_cases h : i < s.length
    · rw [List.getElem_append_left h]
      exact hx i h
    · simp only [List.length_append, List.length_cons, List.length_nil] at hi
      have : i = s.length := by omega
      subst i
      simpa using hb

theorem isClopen_cylinder (s : List Bool) : IsClopen (cylinder s) := by
  induction s using List.reverseRecOn with
  | nil => rw [cylinder_nil]; exact isClopen_univ
  | append_singleton s b ih =>
    have heq : cylinder (s ++ [b]) = cylinder s ∩ (fun x : Branch => x s.length) ⁻¹' {b} :=
      Set.ext fun _ => mem_cylinder_child
    rw [heq]
    exact ih.inter ((isClopen_discrete {b}).preimage (continuous_apply s.length))

def cone (s : List Bool) : Clopens Branch := ⟨cylinder s, isClopen_cylinder s⟩

@[simp] theorem cone_nil : cone [] = ⊤ := Clopens.ext cylinder_nil

theorem cone_le_iff {s t : List Bool} : cone t ≤ cone s ↔ s <+: t :=
  cylinder_subset_iff

theorem cone_children_inf (s : List Bool) :
    cone (s ++ [false]) ⊓ cone (s ++ [true]) = ⊥ := by
  apply Clopens.ext
  ext x
  change (x ∈ cylinder (s ++ [false]) ∧ x ∈ cylinder (s ++ [true])) ↔ False
  rw [mem_cylinder_child, mem_cylinder_child]
  simp_all

theorem cone_children_sup (s : List Bool) :
    cone (s ++ [false]) ⊔ cone (s ++ [true]) = cone s := by
  apply Clopens.ext
  ext x
  change (x ∈ cylinder (s ++ [false]) ∨ x ∈ cylinder (s ++ [true])) ↔ x ∈ cylinder s
  rw [mem_cylinder_child, mem_cylinder_child]
  cases x s.length <;> simp

end InfiniteFamilies
