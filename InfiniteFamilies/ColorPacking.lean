import InfiniteFamilies.ColorAverage

/-! Assign slots to colors first, then thin the slots separately at each coordinate. -/
namespace InfiniteFamilies.Coordinate.ColorStars
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure
variable {n i j k l : ℕ} {s t : Finset ℕ}

variable {r : ℕ → ℕ} {α : ℝ} {q m : ℕ}

theorem slots (b : m ≤ q) (d : ∀ n, (n+1)*m ≤ q*r n) :
    ∃ E : ℕ → ℕ → Finset ℕ, (∀ n, ∀ l < q, (E n l).card ≤ r n) ∧
      ∀ n, ∀ c < n+1, ((range q).filter (fun l => c ∈ E n l)).card = m := by
  choose E h a using fun n => distribute (s := range (n+1)) (q := q)
    (r := r n) (u := fun _ => m) (fun _ _ => b) (by simpa using d n)
  refine ⟨E,fun n l hl => (h n l hl).2,?_⟩
  intro n c hc
  have y := a n c (mem_range.mpr hc)
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at y
  exact y

theorem pack (b : m ≤ q) (d : ∀ n, (n+1)*m ≤ q*r n)
    {u : ℕ → ℕ} (e : ∀ i, u i ≤ m) : Layers (family r) q u := by
  obtain ⟨E,h,a⟩ := slots b d
  let pool := fun i => (range q).filter
    (fun l => color (slot levels i + 1) i ∈ E (slot levels i) l)
  have lim (i) : u i ≤ (pool i).card :=
    (e i).trans_eq (a _ _ (Nat.mod_lt _ (by omega))).symm
  choose t z size using fun i => exists_subset_card_eq (lim i)
  let A := fun l => {i | l ∈ t i}
  refine ⟨A,?_,?_⟩
  · intro l hl s sub n
    refine Or.inr ⟨E n l,h n l hl,?_⟩
    intro i hi
    obtain ⟨p,m⟩ := mem_inter.mp hi
    have y := (mem_filter.mp (z i (sub m))).2
    rwa [slot_eq p] at y
  intro i
  have eq : (range q).filter (fun l => i ∈ A l) = t i := by
    ext l
    exact mem_filter.trans (and_iff_right_of_imp fun hl => (mem_filter.mp (z i hl)).1)
  have v : count q A i = ∑ _l ∈ (range q).filter (fun l => i ∈ A l), (1:ℕ) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro l _
    by_cases h : i ∈ A l <;> simp [h]
  rw [v,eq,sum_const,smul_eq_mul,mul_one,size]

def quota (α : ℝ) (n : ℕ) := ⌈((n:ℝ)+1)*α⌉₊

theorem quota_colors (d : 1 ≤ (k:ℝ)*α) : Colors (family (quota α)) k := by
  have pos : 0 < k := by by_contra! h; norm_num [Nat.eq_zero_of_le_zero h] at d
  have h (n : ℕ) : (n+1)*1 ≤ k*quota α n := by
    have a := Nat.le_ceil (((n:ℝ)+1)*α)
    have e : (n:ℝ)+1 ≤ k*(quota α n:ℝ) := by
      calc
        _ ≤ ((n:ℝ)+1)*(k*α) := le_mul_of_one_le_right (by positivity) d
        _ = (k:ℝ)*(((n:ℝ)+1)*α) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left a (by positivity)
    rw [mul_one]
    exact_mod_cast e
  obtain ⟨A,c,g⟩ := pack (u := fun _ => 1) pos h (fun _ => le_rfl)
  refine ⟨A,c,fun i => ?_⟩
  by_contra! v
  have y := g i
  rw [count,sum_eq_zero (fun l hl => by simp [v l (mem_range.mp hl)])] at y
  exact Nat.zero_ne_one y

theorem quota_round (p : 0 ≤ α) (a : α ≤ 1) (q : ℕ)
    (f : Dual.Star (cover (quota α))) (b : ‖f‖ ≤ α) : Layers (family (quota α)) q (rounds q (cf f)) := by
  have z : ⌊(q:ℝ)*α⌋₊ ≤ q := by
    have g := (Nat.floor_le (show 0 ≤ (q:ℝ)*α by positivity)).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg q) a)
    exact_mod_cast g
  apply pack z
  · intro n
    have d : ((n:ℝ)+1)*(⌊(q:ℝ)*α⌋₊:ℝ) ≤ (q:ℝ)*(quota α n:ℝ) := by
      calc
        _ ≤ ((n:ℝ)+1)*((q:ℝ)*α) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
        _ = (q:ℝ)*(((n:ℝ)+1)*α) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
    exact_mod_cast d
  intro i
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left ((cf_le f i).trans b) (by positivity))

end
end InfiniteFamilies.Coordinate.ColorStars
