import InfiniteFamilies.Coordinates

/-! Disjoint copies of label sets, including zero copies. -/

namespace InfiniteFamilies

/-- Pack the same set into `n` disjoint coordinate ranges. -/
def copies : ℕ → Set ℕ → Set ℕ
  | 0, _ => ∅
  | n+1, S => pack S (copies n S)

theorem copies_finite (n : ℕ) {s : Set ℕ} (hs : s.Finite) : (copies n s).Finite := by
  induction n with
  | zero => exact Set.finite_empty
  | succ n ih => exact pack_finite hs ih

theorem copies_card (n : ℕ) {s : Set ℕ} (hs : s.Finite) :
    (copies n s).ncard = n * s.ncard := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies, pack_card hs (copies_finite n hs), ih, Nat.succ_mul, Nat.add_comm]

theorem copies_inter (n : ℕ) (a b : Set ℕ) :
    copies n a ∩ copies n b = copies n (a ∩ b) := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp only [copies, pack_inter, ih]

theorem tests_copies (n : ℕ) {S : Branch → Set ℕ} (hs : ClopenTests S) :
    ClopenTests (fun x => copies n (S x)) := by
  induction n with
  | zero => intro i; simp [copies, isClopen_empty]
  | succ n ih => exact tests_pack hs ih

end InfiniteFamilies
