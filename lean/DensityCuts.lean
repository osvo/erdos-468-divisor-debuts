import DensityPairs
import DensityWeights

open Finset

namespace Erdos468

/-- A cut `t` and one of the nonunit divisors `i ≤ t`. -/
def sourceCutPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((n.divisors.filter (fun t => 1 < t)).product
    (n.divisors.filter (fun i => 1 < i))).filter (fun p => p.2 ≤ p.1)

def reciprocalCutPair (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (n / p.2, n / p.1)

private theorem div_injective_on_divisors {n a b : ℕ} (hn : n ≠ 0)
    (ha : a ∣ n) (hb : b ∣ n) (h : n / a = n / b) : a = b := by
  have ha0 : a ≠ 0 := by
    intro hz
    subst a
    exact hn (zero_dvd_iff.mp ha)
  have hq0 : 0 < n / a := Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ha) (Nat.pos_of_ne_zero ha0)
  have hprod : (n / a) * a = (n / a) * b := by
    calc
      (n / a) * a = n := Nat.div_mul_cancel ha
      _ = (n / b) * b := (Nat.div_mul_cancel hb).symm
      _ = (n / a) * b := by rw [h]
  exact Nat.mul_left_cancel hq0 hprod

private theorem reciprocalCutPair_injOn {n : ℕ} (hn : n ≠ 0) :
    Set.InjOn (reciprocalCutPair n) (sourceCutPairs n : Set (ℕ × ℕ)) := by
  intro p hp q hq heq
  rcases p with ⟨t, i⟩
  rcases q with ⟨u, j⟩
  have hti : i ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp
    (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1).1
  have htt : t ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp
    (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1).1
  have hju : j ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp
    (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2).1).1
  have huu : u ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp
    (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1).1).1
  simp only [reciprocalCutPair, Prod.mk.injEq] at heq
  have hij : n / i = n / j := heq.1
  have htu : n / t = n / u := heq.2
  exact Prod.ext (div_injective_on_divisors hn htt huu htu)
    (div_injective_on_divisors hn hti hju hij)

private theorem reciprocalCutPair_mem {Y n : ℕ} {p : ℕ × ℕ}
    (hn : 0 < n) (hnY : n ≤ Y) (hp : p ∈ sourceCutPairs n) :
    reciprocalCutPair n p ∈ (divisorPairs Y).filter
      (fun q => q.1 ∣ n ∧ q.2 ∣ n) := by
  rcases p with ⟨t, i⟩
  have ht : t ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp
    (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1).1
  have hi : i ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp
    (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1).1
  have hit : i ≤ t := (Finset.mem_filter.mp hp).2
  have hti0 : 0 < n / t := Nat.div_pos (Nat.le_of_dvd hn ht)
    (Nat.pos_of_dvd_of_pos ht hn)
  have hii0 : 0 < n / i := Nat.div_pos (Nat.le_of_dvd hn hi)
    (Nat.pos_of_dvd_of_pos hi hn)
  have horder : n / t ≤ n / i := by
    gcongr
    exact (Nat.pos_of_dvd_of_pos hi hn).ne'
  change (n / i, n / t) ∈ (divisorPairs Y).filter
    (fun q => q.1 ∣ n ∧ q.2 ∣ n)
  apply Finset.mem_filter.mpr
  constructor
  · change (n / i, n / t) ∈
      (((Ioo 0 (Y + 1)).product (Ioo 0 (Y + 1))).filter (fun q => q.2 ≤ q.1))
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_product.mpr
      exact ⟨Finset.mem_Ioo.mpr ⟨hii0, (Nat.div_le_self _ _).trans_lt (by omega)⟩,
        Finset.mem_Ioo.mpr ⟨hti0, (Nat.div_le_self _ _).trans_lt (by omega)⟩⟩
    · exact horder
  · exact ⟨Nat.div_dvd_of_dvd hi, Nat.div_dvd_of_dvd ht⟩

theorem sourceCutPairs_weight_le {Y n : ℕ} (hn : 0 < n) (hnY : n ≤ Y) :
    (∑ p ∈ sourceCutPairs n, (((n / p.2 : ℕ) : ℝ))⁻¹) ≤
      ∑ q ∈ (divisorPairs Y).filter (fun q => q.1 ∣ n ∧ q.2 ∣ n), (q.1 : ℝ)⁻¹ := by
  have himage :
      (∑ p ∈ sourceCutPairs n, (((n / p.2 : ℕ) : ℝ))⁻¹) =
      ∑ q ∈ (sourceCutPairs n).image (reciprocalCutPair n), (q.1 : ℝ)⁻¹ := by
    rw [Finset.sum_image (reciprocalCutPair_injOn hn.ne')]
    rfl
  have hsubset : (sourceCutPairs n).image (reciprocalCutPair n) ⊆
      (divisorPairs Y).filter (fun q => q.1 ∣ n ∧ q.2 ∣ n) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact reciprocalCutPair_mem hn hnY hp
  rw [himage]
  apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
  intro q _ _
  positivity

theorem cut_sum_eq_pair_weight {n : ℕ} (hn : n ≠ 0) :
    (∑ t ∈ n.divisors.filter (fun t => 1 < t), (prefixSum n t : ℝ) / (n : ℝ)) =
      ∑ p ∈ sourceCutPairs n, (((n / p.2 : ℕ) : ℝ))⁻¹ := by
  unfold sourceCutPairs
  conv_rhs => rw [Finset.sum_filter]
  have hprod :
      (∑ p ∈ (n.divisors.filter (fun t => 1 < t)).product
          (n.divisors.filter (fun i => 1 < i)),
          if p.2 ≤ p.1 then (((n / p.2 : ℕ) : ℝ))⁻¹ else 0) =
      ∑ t ∈ n.divisors.filter (fun t => 1 < t),
        ∑ i ∈ n.divisors.filter (fun i => 1 < i),
          if i ≤ t then (((n / i : ℕ) : ℝ))⁻¹ else 0 := by
    exact Finset.sum_product _ _ _
  rw [hprod]
  apply Finset.sum_congr rfl
  intro t ht
  rw [prefixSum_normalized hn, ← Finset.sum_filter]
  congr 1
  ext i
  simp only [initialDivisors, Finset.mem_filter]
  tauto

theorem cut_weight_le_sourcePairWeight (Y : ℕ) :
    (∑ n ∈ Ioo 0 (Y + 1),
      ∑ t ∈ n.divisors.filter (fun t => 1 < t),
        (prefixSum n t : ℝ) / (n : ℝ)) ≤ sourcePairWeight Y := by
  rw [sourcePairWeight]
  apply Finset.sum_le_sum
  intro n hn
  have hnpos : 0 < n := (Finset.mem_Ioo.mp hn).1
  have hnlt : n < Y + 1 := (Finset.mem_Ioo.mp hn).2
  have hnY : n ≤ Y := by omega
  rw [cut_sum_eq_pair_weight hnpos.ne']
  calc
    (∑ p ∈ sourceCutPairs n, (((n / p.2 : ℕ) : ℝ))⁻¹)
        ≤ ∑ q ∈ (divisorPairs Y).filter (fun q => q.1 ∣ n ∧ q.2 ∣ n),
          (q.1 : ℝ)⁻¹ := sourceCutPairs_weight_le hnpos hnY
    _ = ∑ q ∈ divisorPairs Y,
          if q.1 ∣ n ∧ q.2 ∣ n then (q.1 : ℝ)⁻¹ else 0 := by
      rw [Finset.sum_filter]

theorem cut_weight_le_eight (Y : ℕ) :
    (∑ n ∈ Ioo 0 (Y + 1),
      ∑ t ∈ n.divisors.filter (fun t => 1 < t),
        (prefixSum n t : ℝ) / (n : ℝ)) ≤ 8 * (Y : ℝ) :=
  (cut_weight_le_sourcePairWeight Y).trans (sourcePairWeight_le Y)

end Erdos468
