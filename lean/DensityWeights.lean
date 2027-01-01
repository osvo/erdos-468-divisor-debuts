import DebutBasic

namespace Erdos468

theorem prefixSum_cast_div (n t : ℕ) :
    (prefixSum n t : ℝ) / (n : ℝ) =
      ∑ d ∈ initialDivisors n t, (d : ℝ) / (n : ℝ) := by
  simp [prefixSum, Finset.sum_div]

theorem divisor_ratio_eq_inv {n d : ℕ} (hdiv : d ∣ n) (hn : n ≠ 0) :
    (d : ℝ) / (n : ℝ) = (((n / d : ℕ) : ℝ))⁻¹ := by
  have hd : d ≠ 0 := by
    intro hz
    subst d
    exact hn (zero_dvd_iff.mp hdiv)
  have hq : n / d ≠ 0 := by
    apply Nat.div_ne_zero_iff.mpr
    exact ⟨hd, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv⟩
  have heq : (n : ℝ) = (n / d : ℕ) * (d : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hdiv).symm
  rw [heq]
  have hdreal : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  field_simp

theorem prefixSum_normalized {n t : ℕ} (hn : n ≠ 0) :
    (prefixSum n t : ℝ) / (n : ℝ) =
      ∑ d ∈ initialDivisors n t, (((n / d : ℕ) : ℝ))⁻¹ := by
  rw [prefixSum_cast_div]
  apply Finset.sum_congr rfl
  intro d hd
  exact divisor_ratio_eq_inv (by
    have h := (Finset.mem_filter.mp hd).1
    exact (Nat.mem_divisors.mp h).1) hn

end Erdos468
