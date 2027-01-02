import InfiniteFamilies.HistoryHeight
import InfiniteFamilies.DyadicSlices

/-! A norming subfamily on a tail of a subspace. Either vectors can
be made uniformly flat, or singletons already norm that tail. -/
namespace InfiniteFamilies.Coordinate.LocalPrimal
open Finset Filter Topology
open scoped Classical ZeroAtInfty lp
noncomputable section
variable {F : Set (Finset ℕ)} {hf : FullCover F} {Y : Submodule ℝ (Dual.X hf)}
  {J : Set (Finset ℕ)} {i j n : ℕ} {s : Finset ℕ} {b ε : ℝ}

def Late (x : Dual.X hf) (n : ℕ) := ∀ i < n, x.val i = 0

theorem late_unit (big : ¬ Module.Finite ℝ Y) (n : ℕ) :
    ∃ x : Y, ‖x‖ = 1 ∧ Late x.val n := by
  let L : Y →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x i => x.val.val i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have non : ¬ Function.Injective L := fun h => big (Module.Finite.of_injective L h)
  obtain ⟨a,b,e,ne⟩ := Function.not_injective_iff.mp non
  refine ⟨‖a-b‖⁻¹ • (a-b),norm_smul_inv_norm (sub_ne_zero.mpr ne),?_⟩
  intro i hi
  change ‖a-b‖⁻¹ * (a.val.val i - b.val.val i) = 0
  rw [sub_eq_zero.mpr (show a.val.val i = b.val.val i from congrFun e ⟨i,hi⟩),mul_zero]

def Controls (Y : Submodule ℝ (Dual.X hf)) (J : Set (Finset ℕ)) (N : ℕ) (D : ℝ) :=
  ∀ x : Y, Late x.val N → ∀ b : ℝ, Below J x.val.val b → ‖x‖ ≤ D*b

def Available (Y : Submodule ℝ (Dual.X hf)) (J : Set (Finset ℕ)) :=
  ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∃ x : Y, ‖x‖ = 1 ∧ Late x.val n ∧
    ∀ s ∈ J, (∃ i ∈ s, i < n) → mass s x.val.val ≤ ε

theorem dichotomy (size : Dual.LocalSize F) (big : ¬ Module.Finite ℝ Y) :
    ∃ J ⊆ F, ∃ N D, 0 < D ∧ Controls Y J N D ∧ Available Y J := by
  by_cases flat : ∀ (n : ℕ) (δ : ℝ), 0 < δ →
      ∃ x : Y, ‖x‖ = 1 ∧ Late x.val n ∧ ∀ i, |x.val.val i| ≤ δ
  · refine ⟨F,Set.Subset.rfl,0,1,zero_lt_one,?_,?_⟩
    · intro x _ b h
      rw [one_mul]
      exact (Space.norm_le_iff _ _).mpr h
    intro n ε p
    choose m hm using size
    let M := (range n).sup m
    have pos : 0 < (M : ℝ)+1 := by positivity
    obtain ⟨x,u,l,f⟩ := flat n _ (div_pos p pos)
    refine ⟨x,u,l,?_⟩
    rintro s hs ⟨i,hi,lt⟩
    have c : s.card ≤ M := (hm i s hs hi).trans (le_sup (mem_range.mpr lt))
    calc
      _ ≤ ∑ _i ∈ s, ε / (M+1 : ℝ) := sum_le_sum fun i _ => f i
      _ = (s.card : ℝ) * (ε / (M+1 : ℝ)) := by simp
      _ ≤ (M+1 : ℝ) * (ε / (M+1 : ℝ)) := by
        gcongr
        exact (show (s.card : ℝ) ≤ M by exact_mod_cast c).trans (by linarith)
      _ = ε := by field_simp
  push Not at flat
  obtain ⟨N,δ,p,h⟩ := flat
  refine ⟨Set.range (fun i : ℕ => ({i} : Finset ℕ)),?_,N,δ⁻¹,by positivity,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hf.1 _
  · intro x l b v
    have a (i : ℕ) : |x.val.val i| ≤ b := by
      simpa [mass] using v {i} ⟨i,rfl⟩
    by_cases z : x = 0
    · rw [z,norm_zero]
      exact mul_nonneg (by positivity) ((abs_nonneg _).trans (a 0))
    have t : Late (‖x‖⁻¹ • x : Y).val N := by
      intro i hi
      change ‖x‖⁻¹ * x.val.val i = 0
      rw [l i hi,mul_zero]
    obtain ⟨i,hi⟩ := h _ (norm_smul_inv_norm z) t
    change δ < |‖x‖⁻¹ * x.val.val i| at hi
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),lt_inv_mul_iff₀ (norm_pos_iff.mpr z)] at hi
    rw [le_inv_mul_iff₀ p,mul_comm]
    exact hi.le.trans (a i)
  intro n ε p
  obtain ⟨x,u,l⟩ := late_unit big n
  refine ⟨x,u,l,?_⟩
  rintro _ ⟨i,rfl⟩ ⟨j,hj,lt⟩
  obtain rfl := mem_singleton.mp hj
  simpa [mass,l _ lt] using p.le
end
end InfiniteFamilies.Coordinate.LocalPrimal
