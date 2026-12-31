import InfiniteFamilies.Coordinates

/-! Split Cantor space into two clopen copies while keeping the target bit. -/

namespace InfiniteFamilies

def dropSecond (x : Branch) : Branch :=
  fun j => Nat.casesOn j (x 0) (fun i => x (i+2))

def putSecond (b : Bool) (x : Branch) : Branch :=
  fun j => Nat.casesOn j (x 0) (fun i => Nat.casesOn i b (fun l => x (l+1)))

@[simp] theorem dropSecond_zero (x : Branch) : dropSecond x 0 = x 0 := rfl
@[simp] theorem putSecond_zero (b : Bool) (x : Branch) : putSecond b x 0 = x 0 := rfl
@[simp] theorem putSecond_one (b : Bool) (x : Branch) : putSecond b x 1 = b := rfl

@[simp] theorem dropSecond_putSecond (b : Bool) (x : Branch) :
    dropSecond (putSecond b x) = x := by
  funext j
  cases j <;> rfl

@[simp] theorem putSecond_dropSecond (x : Branch) :
    putSecond (x 1) (dropSecond x) = x := by
  funext j
  match j with
  | 0 | 1 | _ + 2 => rfl

theorem split_cases (x : Branch) :
    (∃ a, x = putSecond false a) ∨ ∃ a, x = putSecond true a := by
  have h := (putSecond_dropSecond x).symm
  cases hx : x 1
  · exact Or.inl ⟨_, hx ▸ h⟩
  · exact Or.inr ⟨_, hx ▸ h⟩

/-- In the second copy all points carry the same first-coordinate set W. -/
def glued (F G : Branch → Set ℕ) (W : Set ℕ) (x : Branch) :=
  if x 1 = false then pack (F (dropSecond x)) ∅ else pack W (G (dropSecond x))

@[simp] theorem glued_left (F G : Branch → Set ℕ) (W : Set ℕ) (x : Branch) :
    glued F G W (putSecond false x) = pack (F x) ∅ := by simp [glued]

@[simp] theorem glued_right (F G : Branch → Set ℕ) (W : Set ℕ) (x : Branch) :
    glued F G W (putSecond true x) = pack W (G x) := by simp [glued]

theorem continuous_dropSecond : Continuous dropSecond := by
  apply continuous_pi
  intro i
  cases i with
  | zero => exact continuous_apply 0
  | succ j => exact continuous_apply (j+2)

theorem continuous_glued {F G : Branch → Set ℕ} (W : Set ℕ)
    (hc : Continuous (code F)) (hg : Continuous (code G)) :
    Continuous (code (glued F G W)) := by
  have constant (A : Set ℕ) : ClopenTests (fun _ => A) := by
    intro i
    by_cases h : i ∈ A
    · simpa [h] using (isClopen_univ : IsClopen (Set.univ : Set Branch))
    · simpa [h] using (isClopen_empty : IsClopen (∅ : Set Branch))
  have fst := tests_pack ((continuous_code_iff F).mp hc) (constant ∅)
  have snd := tests_pack (constant W) ((continuous_code_iff G).mp hg)
  have side : IsClopen {x : Branch | x 1 = false} :=
    (isClopen_discrete {false}).preimage (continuous_apply 1)
  apply (continuous_code_iff _).mpr
  intro i
  have eq : {x | i ∈ glued F G W x} =
      ({x : Branch | x 1 = false} ∩ dropSecond ⁻¹' {a | i ∈ pack (F a) ∅}) ∪
      ({x : Branch | x 1 = false}ᶜ ∩ dropSecond ⁻¹' {a | i ∈ pack W (G a)}) := by
    ext x
    by_cases h : x 1 = false <;> simp [glued, h]
  rw [eq]
  exact (side.inter ((fst i).preimage continuous_dropSecond)).union
    (side.compl.inter ((snd i).preimage continuous_dropSecond))

end InfiniteFamilies
