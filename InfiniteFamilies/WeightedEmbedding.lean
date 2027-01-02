import InfiniteFamilies.WeightedBlocks

/-!
A fixed weighted family gives nearly contractive projections on all
positive restrictions. The pivot is chosen in the first block met.
-/

namespace InfiniteFamilies.Coordinate
open Finset
open scoped Classical
noncomputable section

variable {W : Set (ℕ → ℝ)} {H : Set ℕ} {δ b : ℝ}

namespace Rows
variable (p : Rows W H δ) {a : ℕ → ℝ}

theorem bound_later (ha : SupLE a b)
    {s : Finset ℕ} (hs : s ∈ weightedFaces W) {i x : ℕ} (hx : x ∈ s) (old : x ∈ p.c i)
    {j : ℕ} (later : i < j) :
    mass (s ∩ p.c j) (p.put a) ≤ δ*b / (((j:ℝ)+1)*(j+2)) := by
  have hb := (abs_nonneg _).trans (ha 0)
  have sub : s ∩ p.c j ⊆ s.erase x := by
    intro y h
    obtain ⟨ys,yc⟩ := mem_inter.mp h
    exact mem_erase.mpr ⟨(p.later _ _ later x old y yc).ne',ys⟩
  have cap := (mass_mono (p.w j) sub).trans (hs x hx _ (p.belongs j))
  rw [p.part,div_le_div_iff₀ (p.positive _) (by positivity)]
  calc
    _ ≤ b * ((x:ℝ)+1) * (((j:ℝ)+1)*(j+2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (ha j) cap (mass_nonneg _ _) hb) (by positivity)
    _ = b * (((x:ℝ)+1) * ((j:ℝ)+1) * ((j:ℝ)+2)) := by ring
    _ ≤ b * (δ * mass (p.c j) (p.w j)) :=
      mul_le_mul_of_nonneg_left (p.small i j later x old) hb
    _ = _ := by ring

theorem put_bound (pd : 0 < δ) (ha : SupLE a b) : Below (weightedFaces W) (p.put a) ((1+δ)*b) := by
  intro s hs
  have hb := (abs_nonneg _).trans (ha 0)
  let N := s.sup id + 1
  let q (i : ℕ) := δ*b/((i:ℝ)+1)
  have sum_bound : mass s (p.put a) ≤ ∑ j ∈ range N, mass (s ∩ p.c j) (p.put a) := by
    unfold mass
    have f (j : ℕ) : s ∩ p.c j = s.filter fun x => x ∈ p.c j := by ext; simp
    simp_rw [f, sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun x hx => ?_
    by_cases on : ∃ i, x ∈ p.c i
    · obtain ⟨i,hi⟩ := on
      have mem : i ∈ range N := mem_range.mpr
        ((p.escape i x hi).trans_le ((le_sup (f := id) hx).trans (Nat.le_succ _)))
      exact (le_of_eq (ite_eq_left hi).symm).trans
        (single_le_sum (f := fun j => if x ∈ p.c j then |p.put a x| else 0)
          (fun _ _ => by split <;> simp) mem)
    · rw [p.off_blocks a on,abs_zero]
      exact sum_nonneg fun _ _ => by split <;> simp
  by_cases ex : ∃ n, ∃ x ∈ s, x ∈ p.c n
  · let i := Nat.find ex
    obtain ⟨x,hx,old⟩ := Nat.find_spec ex
    have inside : i ∈ range N := mem_range.mpr
      ((p.escape i x old).trans_le ((le_sup (f := id) hx).trans (Nat.le_succ _)))
    have piece (j : ℕ) :
        mass (s ∩ p.c j) (p.put a) ≤ (if j = i then b else 0) + (q j - q (j+1)) := by
      have eq : q j - q (j+1) = δ*b/(((j:ℝ)+1)*(j+2)) := by
        unfold q
        rw [Nat.cast_succ]
        field_simp
        ring
      rw [eq]
      rcases lt_trichotomy j i with lt | rfl | gt
      · have empty : s ∩ p.c j = ∅ := eq_empty_iff_forall_notMem.mpr
          (fun y h => Nat.find_min ex lt ⟨y,mem_inter.mp h⟩)
        rw [empty,ite_eq_right lt.ne,show mass ∅ (p.put a) = 0 by simp [mass]]
        positivity
      · rw [ite_eq_left rfl,p.part]
        apply le_add_of_le_of_nonneg _ (by positivity)
        rw [div_le_iff₀ (p.positive _)]
        exact mul_le_mul (ha _) (mass_mono _ inter_subset_right) (mass_nonneg _ _) hb
      · rw [ite_eq_right gt.ne',zero_add]
        exact p.bound_later ha hs hx old gt
    refine sum_bound.trans ((sum_le_sum (fun j _ => piece j)).trans ?_)
    rw [sum_add_distrib,sum_ite_eq' _ _ (fun _ => b),ite_eq_left inside,sum_range_sub' q]
    have nonneg : 0 ≤ q N := by unfold q; positivity
    have eq : q 0 = δ*b := by simp [q]
    linarith
  · have eq : mass s (p.put a) = 0 := by
      refine sum_eq_zero fun x hx => abs_eq_zero.mpr (p.off_blocks _ ?_)
      exact fun ⟨i,h⟩ => ex ⟨i,x,hx,h⟩
    rw [eq]
    positivity

theorem read_bound {x : ℕ → ℝ} (h : Below (weightedFaces W) x b) : SupLE (p.read x) b :=
  fun n => (abs_sum_le_sum_abs x _).trans (h _ (p.face n))

theorem put_linear : LinearOn NullSeq p.put := by
  constructor
  · intro a b _ _ i
    by_cases h : ∃ n, i ∈ p.c n
    · obtain ⟨n,hi⟩ := h
      rw [p.on_block _ hi,p.on_block _ hi,p.on_block _ hi,add_mul,add_div]
    · simp [p.off_blocks _ h]
  · intro c a _ i
    by_cases h : ∃ n, i ∈ p.c n
    · obtain ⟨n,hi⟩ := h
      rw [p.on_block _ hi,p.on_block _ hi,mul_assoc,mul_div_assoc]
    · simp [p.off_blocks _ h]

theorem read_linear : LinearOn (InSubspace (weightedFaces W) H) p.read :=
  ⟨fun _ _ _ _ _ => sum_add_distrib,fun _ _ _ _ => (mul_sum _ _ _).symm⟩

theorem put_exhausts (pos : 0 < δ) {a : ℕ → ℝ} (ha : NullSeq a) :
    InSubspace (weightedFaces W) H (p.put a) := by
  classical
  refine ⟨fun i ni => p.off_blocks _ (fun ⟨j,hj⟩ => ni ((p.inside j) hj)),?_⟩
  intro ε he
  have cp : 0 < 1+δ := by positivity
  let b := ε / (1+δ)
  obtain ⟨N,hN⟩ := ha b (div_pos he cp)
  let t : ℕ → ℝ := fun j => if j < N then 0 else a j
  have small : SupLE t b := by
    intro j
    unfold t
    split
    · rw [abs_zero]; exact (div_pos he cp).le
    · exact hN j (by omega)
  refine ⟨(range N).biUnion p.c,fun s hs dis => ?_⟩
  have eq : mass s (p.put a) = mass s (p.put t) := by
    apply sum_congr rfl
    intro x hx
    by_cases h : ∃ i, x ∈ p.c i
    · obtain ⟨i,hi⟩ := h
      have late : ¬ i < N := fun lt =>
        disjoint_left.mp dis hx (mem_biUnion.mpr ⟨i,mem_range.mpr lt,hi⟩)
      rw [p.on_block _ hi,p.on_block _ hi]
      simp [t,late]
    · rw [p.off_blocks _ h,p.off_blocks _ h]
  rw [eq]
  exact (p.put_bound pos small s hs).trans (mul_div_cancel₀ _ cp.ne').le

theorem read_null {x : ℕ → ℝ} (hx : Exhausts (weightedFaces W) x) : NullSeq (p.read x) := by
  intro ε he
  obtain ⟨d,hd⟩ := hx ε he
  refine ⟨d.sup id, fun i hi => (abs_sum_le_sum_abs _ _).trans (hd _ (p.face i) ?_)⟩
  exact disjoint_left.mpr fun x xc xd =>
    (p.escape i x xc).not_ge ((le_sup (f := id) xd).trans hi)

theorem embedding (pos : 0 < δ) : Embeds (weightedFaces W) H (1+δ) p.put := by
  refine ⟨p.put_linear,fun _ h => p.put_exhausts pos h,fun _ _ _ ha => p.put_bound pos ha,?_⟩
  intro a _ b h
  have le := p.read_bound h
  rwa [p.read_put] at le

end Rows

theorem retract_of_infinite_weight (pt : PointFinite W) (big : ¬ FinWeights W H)
    (pd : 0 < δ) : Retract (weightedFaces W) H (1+δ) := by
  obtain ⟨p⟩ := rows_exist pt big pd
  exact ⟨p.put,p.read,p.embedding pd,p.read_linear,fun _ hx => p.read_null hx.2,
    fun _ _ _ h => p.read_bound h,fun a _ => p.read_put a⟩

theorem weighted_ideal (pt : PointFinite W) (H : Set ℕ) :
    ¬ ContainsC0 (weightedFaces W) H ↔ FinWeights W H := by
  refine ⟨fun no => ?_,no_copy_of_fin⟩
  by_contra big
  obtain ⟨T,_,emb,_⟩ := retract_of_infinite_weight pt big one_pos
  exact no ⟨_,by norm_num,T,emb⟩

end
end InfiniteFamilies.Coordinate
