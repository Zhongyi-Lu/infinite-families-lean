import InfiniteFamilies.ProductFaces

/-! Simultaneous rounding of coefficient sequences by equal averages of signed faces. -/
namespace InfiniteFamilies.Coordinate.Boundary
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {F : Set (Finset ℕ)} {hf : FullCover F} {s t : Finset ℕ} {i j n : ℕ}

variable {q k : ℕ} {u : ℕ → ℕ} {E : ℕ → Set ℕ}

def count (q : ℕ) (E : ℕ → Set ℕ) (i : ℕ) :=
  ∑ l ∈ range q, (if i ∈ E l then 1 else 0 : ℕ)

def Layers (F : Set (Finset ℕ)) (q : ℕ) (u : ℕ → ℕ) :=
  ∃ E : ℕ → Set ℕ, (∀ l < q, Face F (E l)) ∧ ∀ i, count q E i = u i

theorem sign_face (hf : FullCover F) {A : Set ℕ} (a : Face F A) (b : ℕ → ℝ) :
    ∃ f ∈ W hf, ∀ i, cf f i = if i ∈ A then orient (b i) else 0 := by
  apply signed
  · intro t m
    refine a t ?_
    intro i hi
    by_contra e
    exact m hi (ite_eq_right e)
  intro i h
  split
  · exact abs_orient _
  · exact False.elim (h (ite_eq_right ‹_›))

theorem average (hf : FullCover F) (L : Layers F q u) (p : 0 < q) (b : ℕ → ℝ) :
    ∃ f ∈ convexHull ℝ (W hf), ∀ i, cf f i = orient (b i) * ((u i : ℝ)/q) := by
  obtain ⟨E,a,d⟩ := L
  have e (l : ℕ) : ∃ f ∈ W hf, l < q → ∀ i, cf f i = if i ∈ E l then orient (b i) else 0 := by
    by_cases m : l < q
    · obtain ⟨f,h,g⟩ := sign_face hf (a l m) b
      exact ⟨f,h,fun _ => g⟩
    obtain ⟨f,h,_⟩ := sign_face hf (a 0 p) b
    exact ⟨f,h,fun h => (m h).elim⟩
  choose f wet g using e
  let w := fun _ : ℕ => (q : ℝ)⁻¹
  have one : ∑ l ∈ range q, w l = 1 := by
    simp [w,ne_of_gt p]
  refine ⟨_, (convex_convexHull ℝ (W hf)).sum_mem
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) one
    (fun l _ => subset_convexHull ℝ _ (wet l)),?_⟩
  intro i
  let ev : Dual.Star hf →ₗ[ℝ] ℝ :=
    { toFun := fun f => cf f i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change ev _ = _
  rw [← d i,count,map_sum,Nat.cast_sum,sum_div,mul_sum]
  apply sum_congr rfl
  intro l hl
  change (q : ℝ)⁻¹ * cf (f l) i = _
  rw [g l (mem_range.mp hl)]
  by_cases m : i ∈ E l <;> simp [m,div_eq_mul_inv,mul_comm]

def rounds (q : ℕ) (a : ℕ → ℝ) (i : ℕ) := ⌊(q : ℝ) * |a i|⌋₊

theorem round_error (p : 0 < q) (a : ℕ → ℝ) (i : ℕ) :
    |a i - orient (a i) * ((rounds q a i : ℝ) / q)| ≤ (q : ℝ)⁻¹ := by
  have pos : 0 < (q : ℝ) := by exact_mod_cast p
  rw [← mul_abs (a i)]
  have eq : orient (orient (a i) * |a i|) = orient (a i) := by rw [mul_abs]
  rw [eq,← mul_sub,abs_mul,abs_orient,one_mul]
  have h := Nat.floor_le (show 0 ≤ (q:ℝ) * |a i| by positivity)
  have g := Nat.lt_floor_add_one ((q:ℝ) * |a i|)
  rw [sub_div' pos.ne',abs_div,abs_of_pos pos,← one_div,div_le_div_iff_of_pos_right pos]
  unfold rounds
  rw [abs_le,mul_comm |a i|]
  constructor <;> linarith

theorem round_approx (c : Colors F k) (f : Dual.Star hf)
    (p : 0 < q) (h : Layers F q (rounds q (cf f))) :
    ∃ g ∈ convexHull ℝ (W hf), ‖f - g‖ ≤ (k:ℝ) * (q:ℝ)⁻¹ := by
  obtain ⟨g,m,e⟩ := average hf h p (cf f)
  refine ⟨g,m,c.op_bound (by positivity) fun i => ?_⟩
  change |cf f i - cf g i| ≤ _
  rw [e]
  exact round_error p (cf f) i

end
end InfiniteFamilies.Coordinate.Boundary
