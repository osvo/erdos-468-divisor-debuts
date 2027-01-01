import DebutRoots
import Mathlib.Data.Nat.Log

/-! A generation rule for the cofactor set using only nondecreasing
prime extensions. Prime lists need only reach the square root of the cap. -/

namespace Erdos468.Inverse
open Finset
variable {a b p X : ℕ}

def extensions (X a : ℕ) : Finset ℕ :=
  ((Icc (largest a) (X / a).sqrt).filter Nat.Prime).image (fun p => p * a)

def tree (X : ℕ) : ℕ → Finset ℕ
  | 0 => if 2 ≤ X then {1} else ∅
  | d + 1 => let old := tree X d
             old ∪ old.biUnion (extensions X)

theorem largest_one : largest 1 = 1 := by simp [largest]

theorem largest_extension (ha : 0 < a) (hp : Nat.Prime p) (h : largest a ≤ p) :
    largest (p * a) = p := by
  have hn := mul_ne_zero hp.ne_zero ha.ne'
  refine le_antisymm (max_le hp.one_lt.le (Finset.sup_le_iff.mpr ?_))
    (prime_le_largest hp (dvd_mul_right p a) hn)
  intro q hq
  obtain ⟨hqp, hd, _⟩ := Nat.mem_primeFactors.mp hq
  rcases hqp.dvd_mul.mp hd with hd | hd
  · exact Nat.le_of_dvd hp.pos hd
  · exact (prime_le_largest hqp hd ha.ne').trans h

theorem cofactor_iff : b ∈ cofactors X ↔ 0 < b ∧ max 2 (largest b) * b ≤ X := by
  simp only [cofactors, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
    ⟨⟨h.1, (Nat.le_mul_of_pos_left b (show 0 < max 2 (largest b) by omega)).trans h.2⟩, h.2⟩⟩

theorem tree_sound (X d : ℕ) : tree X d ⊆ cofactors X := by
  induction d with
  | zero =>
    intro b hb
    simp only [tree] at hb
    split at hb
    · have h := mem_singleton.mp hb
      subst b
      rw [cofactor_iff, largest_one]
      omega
    · exact (notMem_empty _ hb).elim
  | succ d ih =>
    intro b hb
    rw [tree] at hb
    rcases mem_union.mp hb with ho | hn
    · exact ih ho
    obtain ⟨a, ha, he⟩ := mem_biUnion.mp hn
    obtain ⟨p, hpm, rfl⟩ := mem_image.mp he
    obtain ⟨hI, hp⟩ := mem_filter.mp hpm
    obtain ⟨hl, hs⟩ := mem_Icc.mp hI
    have hap := (cofactor_iff.mp (ih ha)).1
    rw [cofactor_iff, largest_extension hap hp hl, max_eq_right hp.two_le, ← mul_assoc]
    exact ⟨Nat.mul_pos hp.pos hap, (Nat.le_div_iff_mul_le hap).mp (Nat.le_sqrt.mp hs)⟩

theorem tree_complete (d : ℕ) (hb : b ∈ cofactors X) (hlt : b < 2 ^ (d+1)) :
    b ∈ tree X d := by
  induction d generalizing b with
  | zero =>
    obtain ⟨hb0, hk⟩ := cofactor_iff.mp hb
    have heq : b = 1 := by omega
    subst b
    rw [largest_one] at hk
    rw [tree, if_pos (by omega : 2 ≤ X)]
    exact mem_singleton_self _
  | succ d ih =>
    rw [tree]
    apply mem_union.mpr
    obtain ⟨hb0, hk⟩ := cofactor_iff.mp hb
    by_cases hb1 : b = 1
    · left
      apply ih hb
      have h := Nat.one_lt_two_pow (show d+1 ≠ 0 by omega)
      exact hb1 ▸ h
    · right
      obtain ⟨hp, hd⟩ := largest_spec (show 1 < b by omega)
      generalize he : largest b = p at hp hd hk
      obtain ⟨a, rfl⟩ := hd
      have ha : 0 < a := Nat.pos_of_ne_zero (right_ne_zero_of_mul hb0.ne')
      have hla : largest a ≤ p :=
        (largest_le_of_dvd (dvd_mul_left a p) hb0.ne').trans he.le
      rw [max_eq_right hp.two_le, ← mul_assoc] at hk
      have haX : a ∈ cofactors X := by
        apply cofactor_iff.mpr
        refine ⟨ha, (Nat.mul_le_mul_right a ?_).trans hk⟩
        exact (max_le hp.two_le hla).trans (Nat.le_mul_of_pos_left _ hp.pos)
      have halt : a < 2^(d+1) := by
        have h2 := Nat.mul_le_mul_right a hp.two_le
        rw [pow_succ 2 (d+1)] at hlt
        omega
      refine mem_biUnion.mpr ⟨a, ih haX halt, mem_image.mpr ⟨p, ?_, rfl⟩⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hla, Nat.le_sqrt.mpr
        ((Nat.le_div_iff_mul_le ha).mpr hk)⟩, hp⟩

theorem tree_eq (X : ℕ) : tree X (Nat.log 2 X) = cofactors X := by
  apply Subset.antisymm (tree_sound _ _)
  intro b hb
  apply tree_complete _ hb
  have hbx := (mem_Icc.mp (mem_filter.mp hb).1).2
  exact hbx.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X)

end Erdos468.Inverse
