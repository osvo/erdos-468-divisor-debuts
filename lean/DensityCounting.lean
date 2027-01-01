import DensityCuts
import DensityBridge

open Finset
open scoped Classical

namespace Erdos468

private def highCuts (n : ℕ) : Finset ℕ :=
  (n.divisors.filter (fun t => 1 < t)).filter (fun t => 16 * n ≤ prefixSum n t)

private theorem highCuts_card_le_weight {n : ℕ} (hn : 0 < n) :
    (highCuts n).card ≤
      (1 / 16 : ℝ) *
        ∑ t ∈ n.divisors.filter (fun t => 1 < t),
          (prefixSum n t : ℝ) / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    ((highCuts n).card : ℝ) = ∑ t ∈ highCuts n, (1 : ℝ) := by simp
    _ ≤ ∑ t ∈ highCuts n, (1 / 16 : ℝ) *
          ((prefixSum n t : ℝ) / (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro t ht
      have hhigh : 16 * n ≤ prefixSum n t := (Finset.mem_filter.mp ht).2
      have hhighR : (16 : ℝ) * (n : ℝ) ≤ (prefixSum n t : ℝ) := by
        exact_mod_cast hhigh
      have hratio : (16 : ℝ) ≤ (prefixSum n t : ℝ) / (n : ℝ) :=
        (le_div_iff₀ hnR).2 hhighR
      calc
        (1 : ℝ) = (1 / 16 : ℝ) * 16 := by norm_num
        _ ≤ (1 / 16 : ℝ) * ((prefixSum n t : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio (by norm_num)
    _ ≤ ∑ t ∈ n.divisors.filter (fun t => 1 < t),
          (1 / 16 : ℝ) * ((prefixSum n t : ℝ) / (n : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro t _ _
        positivity
    _ = (1 / 16 : ℝ) * ∑ t ∈ n.divisors.filter (fun t => 1 < t),
          (prefixSum n t : ℝ) / (n : ℝ) := by rw [mul_sum]

private def highTargets (X : ℕ) : Finset ℕ :=
  (Ioo 0 (X / 16 + 1)).biUnion (fun n => (highCuts n).image (prefixSum n))

private theorem good_subset_highTargets (X : ℕ) :
    (range X).filter (fun N => SmallWitness N (1 / 16 : ℝ)) ⊆ highTargets X := by
  intro N hN
  have hNX : N < X := Finset.mem_range.mp (Finset.mem_filter.mp hN).1
  obtain ⟨n, hDn, hsmall⟩ := (Finset.mem_filter.mp hN).2
  obtain ⟨t, htdiv, hn0, ht1, hprefix⟩ := mem_D.mp hDn
  have hratio : (16 : ℝ) * (n : ℝ) ≤ (N : ℝ) := by
    norm_num at hsmall ⊢
    nlinarith
  have hnat : 16 * n ≤ N := by exact_mod_cast hratio
  have hnY : n ≤ X / 16 := by omega
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  apply Finset.mem_biUnion.mpr
  refine ⟨n, Finset.mem_Ioo.mpr ⟨hnpos, by omega⟩, ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨t, ?_, hprefix⟩
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_filter.mpr
    exact ⟨Nat.mem_divisors.mpr ⟨htdiv, hn0⟩, ht1⟩
  · simpa [hprefix] using hnat

private theorem good_card_le_highCuts (X : ℕ) :
    ((range X).filter (fun N => SmallWitness N (1 / 16 : ℝ))).card ≤
      ∑ n ∈ Ioo 0 (X / 16 + 1), (highCuts n).card := by
  calc
    ((range X).filter (fun N => SmallWitness N (1 / 16 : ℝ))).card
        ≤ (highTargets X).card := Finset.card_le_card (good_subset_highTargets X)
    _ ≤ ∑ n ∈ Ioo 0 (X / 16 + 1), ((highCuts n).image (prefixSum n)).card := by
      exact Finset.card_biUnion_le
    _ ≤ ∑ n ∈ Ioo 0 (X / 16 + 1), (highCuts n).card := by
      apply Finset.sum_le_sum
      intro n hn
      exact Finset.card_image_le

private theorem good_ncard_eq_filter (X : ℕ) :
    (goodSet (1 / 16 : ℝ) ∩ Set.Iio X).ncard =
      ((range X).filter (fun N => SmallWitness N (1 / 16 : ℝ))).card := by
  have hs : (((range X).filter (fun N => SmallWitness N (1 / 16 : ℝ))) : Set ℕ) =
      goodSet (1 / 16 : ℝ) ∩ Set.Iio X := by
    ext N
    simp [goodSet, and_comm]
  rw [← hs]
  exact Set.ncard_coe_finset _

theorem half_density_bound_468 (X : ℕ) :
    2 * (goodSet (1 / 16 : ℝ) ∩ Set.Iio X).ncard ≤ X := by
  let Y := X / 16
  have hcard : (((range X).filter
      (fun N => SmallWitness N (1 / 16 : ℝ))).card : ℝ) ≤
      ∑ n ∈ Ioo 0 (Y + 1), ((highCuts n).card : ℝ) := by
    exact_mod_cast good_card_le_highCuts X
  have hweight : (∑ n ∈ Ioo 0 (Y + 1), ((highCuts n).card : ℝ)) ≤
      (1 / 16 : ℝ) * (8 * (Y : ℝ)) := by
    calc
      (∑ n ∈ Ioo 0 (Y + 1), ((highCuts n).card : ℝ))
          ≤ ∑ n ∈ Ioo 0 (Y + 1), (1 / 16 : ℝ) *
            (∑ t ∈ n.divisors.filter (fun t => 1 < t),
              (prefixSum n t : ℝ) / (n : ℝ)) := by
                apply Finset.sum_le_sum
                intro n hn
                exact highCuts_card_le_weight (Finset.mem_Ioo.mp hn).1
      _ = (1 / 16 : ℝ) * (∑ n ∈ Ioo 0 (Y + 1),
            ∑ t ∈ n.divisors.filter (fun t => 1 < t),
              (prefixSum n t : ℝ) / (n : ℝ)) := by rw [mul_sum]
      _ ≤ (1 / 16 : ℝ) * (8 * (Y : ℝ)) :=
        mul_le_mul_of_nonneg_left (cut_weight_le_eight Y) (by norm_num)
  have hYX : Y ≤ X := Nat.div_le_self X 16
  have hYXreal : (Y : ℝ) ≤ (X : ℝ) := by exact_mod_cast hYX
  rw [good_ncard_eq_filter]
  have hfinal : 2 * (((range X).filter
      (fun N => SmallWitness N (1 / 16 : ℝ))).card : ℝ) ≤ (X : ℝ) := by
    nlinarith
  exact_mod_cast hfinal

theorem negative_FC_468_witness_questions :
    (¬ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → SmallWitness N ε) ∧
    (¬ ∃ E : Set ℕ, densityZero E ∧
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
        ∀ N : ℕ, N₀ ≤ N → N ∉ E → SmallWitness N ε) :=
  half_density_refutes_FC_questions (1 / 16) (by norm_num) half_density_bound_468

end Erdos468
