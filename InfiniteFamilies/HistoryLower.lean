import InfiniteFamilies.HistoryLedger

/-! A finite vector supported on first marked nodes norms all the
chosen block functionals simultaneously, with arbitrary signs. -/
namespace InfiniteFamilies.Coordinate.History
open Finset Filter Topology
open scoped Classical lp
noncomputable section
variable {s t h : Finset ℕ} {i j k n N : ℕ} {x g : ℕ → ℝ} {a b : ℝ}

def orient (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1

theorem abs_orient (a) : |orient a| = 1 := by unfold orient; split <;> simp

theorem mul_orient (a) : a * orient a = |a| := by
  unfold orient
  split
  next h => simp [abs_of_nonneg h]
  next h => simp [abs_of_neg (lt_of_not_ge h)]

def witness (x g : ℕ → ℝ) (N i : ℕ) :=
  if i ∈ first g N then orient (x (level i)) else 0

theorem witness_mass (x g : ℕ → ℝ) (N) (s : Finset ℕ) :
    mass s (witness x g N) = (s.filter (· ∈ first g N)).card := by
  simp [mass,witness,apply_ite abs,abs_orient]

theorem witness_unit (x g : ℕ → ℝ) (N) : Below family (witness x g N) 1 := by
  rintro s (a|⟨⟨n,h,m,sub⟩,_⟩)
  · rw [witness_mass]
    exact_mod_cast (card_le_card (filter_subset _ _)).trans a
  rw [witness_mass]
  exact_mod_cast (card_le_card (filter_subset_filter _ sub)).trans (first_unique m g N)

def testVector (x g : ℕ → ℝ) (N : ℕ) : Dual.X cover :=
  Space.make cover (x := witness x g N) (by
    let d := (range N).biUnion fun n => (states n).biUnion fun h =>
      (range (size n)).image (node n h)
    apply Space.finite_mem (fun i hi => (hi (Set.mem_univ i)).elim) (s := d)
    intro i hi
    apply ite_eq_right
    rintro ⟨n,l,h,a,j,b,rfl,_⟩
    exact hi (mem_biUnion.mpr ⟨n,mem_range.mpr l,mem_biUnion.mpr
      ⟨h,a,mem_image_of_mem _ b⟩⟩))

theorem test_norm (x g : ℕ → ℝ) (N) : ‖testVector x g N‖ ≤ 1 :=
  (Space.norm_le_iff _ _).mpr (witness_unit _ _ _)

theorem test_zero (x g : ℕ → ℝ) (l : N ≤ n) :
    block n (testVector x g N).val = 0 := by
  refine Eq.trans (law_eq ?_) (law_const n 0)
  intro h a
  refine Eq.trans ?_ (mean_const n 0)
  change mean n (fun j => witness x g N (node n h j)) = _
  unfold mean
  congr 1
  exact sum_congr rfl fun j hj => ite_eq_right (fun e =>
    l.not_gt ((first_iff a hj).mp e).1)

theorem test_block (x g : ℕ → ℝ) (l : n < N) :
    block n (testVector x g N).val =
      orient (x n) * (mean n (flag n (mark g n)) * law n (live g)) := by
  rw [← law_mul,← law_mul]
  apply law_eq
  intro h a
  change mean n (fun j => witness x g N (node n h j)) = _
  rw [mul_comm (mean _ _) (live _ _),← mean_mul,← mean_mul]
  unfold mean
  congr 1
  apply sum_congr rfl
  intro j b
  by_cases c : clean g h <;> by_cases r : rate n j ≤ mark g n <;>
    simp [witness,first_iff a b,l,c,r,level_node,flag,live]

theorem test_lower (p : Unit g) (x : ℕ → ℝ) (l : n < N) :
    |x n| * (g n / 8) ≤ x n * block n (testVector x g N).val := by
  rw [test_block _ _ l,← mul_assoc,mul_orient]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have a := mark_lb (p.1 n) (p.le n)
  rw [show g n / 8 = g n / 4 * (1/2) by ring]
  exact mul_le_mul a (p.live_bound n) (by norm_num) ((div_nonneg (p.1 n) (by norm_num)).trans a)

end
end InfiniteFamilies.Coordinate.History
