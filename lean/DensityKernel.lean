import DebutBasic

open Finset

namespace Erdos468

/-- A finite majorant for the ordered reciprocal-divisor-pair kernel. -/
noncomputable def orderedPairKernel (Y : ℕ) : ℝ :=
  ∑ a ∈ Ioo 0 (Y + 1), ((a : ℝ)⁻¹) *
    ∑ b ∈ Ioo (a - 1) (Y + 1), (((b : ℝ) ^ 2)⁻¹)

theorem orderedPairKernel_le_four (Y : ℕ) : orderedPairKernel Y ≤ 4 := by
  have hinner (a : ℕ) (ha : a ∈ Ioo 0 (Y + 1)) :
      (∑ b ∈ Ioo (a - 1) (Y + 1), (((b : ℝ) ^ 2)⁻¹)) ≤ 2 / (a : ℝ) := by
    have h := (sum_Ioo_inv_sq_le (a - 1) (Y + 1) (α := ℝ))
    have ha1 : 1 ≤ a := (Finset.mem_Ioo.mp ha).1
    have hcast : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by
      rw [Nat.cast_sub ha1]
      norm_num
    simpa [hcast] using h
  calc
    orderedPairKernel Y ≤ ∑ a ∈ Ioo 0 (Y + 1), (a : ℝ)⁻¹ * (2 / (a : ℝ)) := by
      unfold orderedPairKernel
      apply sum_le_sum
      intro a ha
      exact mul_le_mul_of_nonneg_left (hinner a ha) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = 2 * ∑ a ∈ Ioo 0 (Y + 1), (((a : ℝ) ^ 2)⁻¹) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      have ha0 : (a : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (Finset.mem_Ioo.mp ha).1)
      field_simp
    _ ≤ 2 * (2 : ℝ) := by
      gcongr
      simpa using (sum_Ioo_inv_sq_le 0 (Y + 1) (α := ℝ))
    _ = 4 := by norm_num

/-- The universal elementary constant in the gcd parametrization. -/
theorem triple_reciprocal_kernel_le_eight (Y : ℕ) :
    (∑ g ∈ Ioo 0 (Y + 1), (((g : ℝ) ^ 2)⁻¹) * orderedPairKernel Y) ≤ 8 := by
  calc
    (∑ g ∈ Ioo 0 (Y + 1), (((g : ℝ) ^ 2)⁻¹) * orderedPairKernel Y)
        = (∑ g ∈ Ioo 0 (Y + 1), (((g : ℝ) ^ 2)⁻¹)) * orderedPairKernel Y := by
            rw [sum_mul]
    _ ≤ 2 * 4 := by
      apply mul_le_mul
      · simpa using (sum_Ioo_inv_sq_le 0 (Y + 1) (α := ℝ))
      · exact orderedPairKernel_le_four Y
      · unfold orderedPairKernel
        exact sum_nonneg (fun g hg => mul_nonneg
          (inv_nonneg.mpr (Nat.cast_nonneg _))
          (sum_nonneg (fun b hb => inv_nonneg.mpr (sq_nonneg _))))
      · norm_num
    _ = 8 := by norm_num

end Erdos468
