import DensityKernel

open Finset

namespace Erdos468

def divisorPairs (Y : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioo 0 (Y + 1)).product (Ioo 0 (Y + 1))).filter (fun p => p.2 ≤ p.1)

def divisorTriples (Y : ℕ) : Finset (ℕ × (ℕ × ℕ)) :=
  ((Ioo 0 (Y + 1)).product ((Ioo 0 (Y + 1)).product (Ioo 0 (Y + 1)))).filter
    (fun p => p.2.1 ≤ p.2.2)

def gcdTriple (p : ℕ × ℕ) : ℕ × (ℕ × ℕ) :=
  (Nat.gcd p.1 p.2, (p.2 / Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2))

private theorem gcdTriple_injective : Function.Injective gcdTriple := by
  intro p q h
  rcases p with ⟨d, e⟩
  rcases q with ⟨d', e'⟩
  simp only [gcdTriple, Prod.mk.injEq] at h ⊢
  obtain ⟨hg, ha, hb⟩ := h
  have hde : Nat.gcd d e * (d / Nat.gcd d e) = d :=
    by simpa [mul_comm] using (Nat.div_mul_cancel (Nat.gcd_dvd_left d e))
  have hd'e' : Nat.gcd d' e' * (d' / Nat.gcd d' e') = d' :=
    by simpa [mul_comm] using (Nat.div_mul_cancel (Nat.gcd_dvd_left d' e'))
  have he : Nat.gcd d e * (e / Nat.gcd d e) = e :=
    by simpa [mul_comm] using (Nat.div_mul_cancel (Nat.gcd_dvd_right d e))
  have he' : Nat.gcd d' e' * (e' / Nat.gcd d' e') = e' :=
    by simpa [mul_comm] using (Nat.div_mul_cancel (Nat.gcd_dvd_right d' e'))
  have hb' : d / Nat.gcd d e = d' / Nat.gcd d e := by simpa only [← hg] using hb
  have ha' : e / Nat.gcd d e = e' / Nat.gcd d e := by simpa only [← hg] using ha
  constructor
  · calc
      d = Nat.gcd d e * (d / Nat.gcd d e) := hde.symm
      _ = Nat.gcd d' e' * (d' / Nat.gcd d' e') := by rw [hb', hg]
      _ = d' := hd'e'
  · calc
      e = Nat.gcd d e * (e / Nat.gcd d e) := he.symm
      _ = Nat.gcd d' e' * (e' / Nat.gcd d' e') := by rw [ha', hg]
      _ = e' := he'

private theorem gcdTriple_mem {Y : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ divisorPairs Y) : gcdTriple p ∈ divisorTriples Y := by
  rcases p with ⟨d, e⟩
  have hd0 : 0 < d := (Finset.mem_Ioo.mp (Finset.mem_product.mp
    (Finset.mem_filter.mp hp).1).1).1
  have he0 : 0 < e := (Finset.mem_Ioo.mp (Finset.mem_product.mp
    (Finset.mem_filter.mp hp).1).2).1
  have hdY : d < Y + 1 := (Finset.mem_Ioo.mp (Finset.mem_product.mp
    (Finset.mem_filter.mp hp).1).1).2
  have heY : e < Y + 1 := (Finset.mem_Ioo.mp (Finset.mem_product.mp
    (Finset.mem_filter.mp hp).1).2).2
  have hed : e ≤ d := (Finset.mem_filter.mp hp).2
  have hg0 : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e hd0
  have hgY : Nat.gcd d e < Y + 1 :=
    (Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d e)).trans_lt hdY
  have ha0 : 0 < e / Nat.gcd d e :=
    Nat.div_pos (Nat.le_of_dvd he0 (Nat.gcd_dvd_right d e)) hg0
  have hb0 : 0 < d / Nat.gcd d e :=
    Nat.div_pos (Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d e)) hg0
  have haY : e / Nat.gcd d e < Y + 1 := (Nat.div_le_self _ _).trans_lt heY
  have hbY : d / Nat.gcd d e < Y + 1 := (Nat.div_le_self _ _).trans_lt hdY
  have hab : e / Nat.gcd d e ≤ d / Nat.gcd d e := Nat.div_le_div_right hed
  change (Nat.gcd d e, (e / Nat.gcd d e, d / Nat.gcd d e)) ∈
    (((Ioo 0 (Y + 1)).product ((Ioo 0 (Y + 1)).product (Ioo 0 (Y + 1)))).filter
      (fun p => p.2.1 ≤ p.2.2))
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_Ioo.mpr ⟨hg0, hgY⟩
    · apply Finset.mem_product.mpr
      exact ⟨Finset.mem_Ioo.mpr ⟨ha0, haY⟩, Finset.mem_Ioo.mpr ⟨hb0, hbY⟩⟩
  · exact hab

noncomputable def pairTerm (p : ℕ × ℕ) : ℝ :=
  (((p.1 : ℝ) * (Nat.lcm p.1 p.2 : ℝ)))⁻¹

noncomputable def tripleTerm (q : ℕ × (ℕ × ℕ)) : ℝ :=
  ((q.1 : ℝ) ^ 2)⁻¹ * (q.2.1 : ℝ)⁻¹ * ((q.2.2 : ℝ) ^ 2)⁻¹

private theorem pairTerm_gcdTriple {d e : ℕ} (hd : 0 < d) :
    pairTerm (d, e) = tripleTerm (gcdTriple (d, e)) := by
  let g := Nat.gcd d e
  let a := e / g
  let b := d / g
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have hdNat : g * b = d := by
    dsimp [g, b]
    simpa [mul_comm] using (Nat.div_mul_cancel (Nat.gcd_dvd_left d e))
  have heNat : g * a = e := by
    dsimp [g, a]
    simpa [mul_comm] using (Nat.div_mul_cancel (Nat.gcd_dvd_right d e))
  have hlNat : g * Nat.lcm d e = d * e := Nat.gcd_mul_lcm d e
  have hdR : (d : ℝ) = (g : ℝ) * (b : ℝ) := by exact_mod_cast hdNat.symm
  have heR : (e : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast heNat.symm
  have hlR : (Nat.lcm d e : ℝ) = (d : ℝ) * (e : ℝ) / (g : ℝ) := by
    apply (eq_div_iff hgR).2
    have h : (g : ℝ) * (Nat.lcm d e : ℝ) = (d : ℝ) * (e : ℝ) := by
      exact_mod_cast hlNat
    nlinarith
  unfold pairTerm tripleTerm gcdTriple
  change ((d : ℝ) * (Nat.lcm d e : ℝ))⁻¹ =
    (((g : ℝ) ^ 2)⁻¹) * (a : ℝ)⁻¹ * ((b : ℝ) ^ 2)⁻¹
  rw [hlR, hdR, heR]
  field_simp

private theorem triple_sum_eq (Y : ℕ) :
    (∑ q ∈ divisorTriples Y, tripleTerm q) =
      ∑ g ∈ Ioo 0 (Y + 1), (((g : ℝ) ^ 2)⁻¹) * orderedPairKernel Y := by
  classical
  have hfilter (a : ℕ) (ha : a ∈ Ioo 0 (Y + 1)) :
      ((Ioo 0 (Y + 1)).filter (fun b => a ≤ b)) = Ioo (a - 1) (Y + 1) := by
    ext b
    have ha0 : 0 < a := (Finset.mem_Ioo.mp ha).1
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    omega
  unfold divisorTriples
  rw [Finset.sum_filter]
  have hprod :
      (∑ p ∈ (Ioo 0 (Y + 1)).product
          ((Ioo 0 (Y + 1)).product (Ioo 0 (Y + 1))),
          if p.2.1 ≤ p.2.2 then tripleTerm p else 0) =
      ∑ g ∈ Ioo 0 (Y + 1), ∑ ab ∈ (Ioo 0 (Y + 1)).product (Ioo 0 (Y + 1)),
        if ab.1 ≤ ab.2 then tripleTerm (g, ab) else 0 := by
    exact Finset.sum_product _ _ _
  rw [hprod]
  apply Finset.sum_congr rfl
  intro g hg
  have hprod2 :
      (∑ ab ∈ (Ioo 0 (Y + 1)).product (Ioo 0 (Y + 1)),
        if ab.1 ≤ ab.2 then tripleTerm (g, ab) else 0) =
      ∑ a ∈ Ioo 0 (Y + 1), ∑ b ∈ Ioo 0 (Y + 1),
        if a ≤ b then tripleTerm (g, (a, b)) else 0 := by
    exact Finset.sum_product _ _ _
  rw [hprod2]
  unfold orderedPairKernel
  rw [mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← mul_assoc, mul_sum]
  simp only [tripleTerm]
  rw [← Finset.sum_filter]
  rw [hfilter a ha]

/-- The finite reciprocal lcm kernel has a bound independent of `Y`. -/
theorem ordered_lcm_kernel_le_eight (Y : ℕ) :
    (∑ p ∈ divisorPairs Y, pairTerm p) ≤ 8 := by
  have himage :
      (∑ p ∈ divisorPairs Y, pairTerm p) =
      ∑ q ∈ (divisorPairs Y).image gcdTriple, tripleTerm q := by
    rw [Finset.sum_image (gcdTriple_injective.injOn)]
    apply Finset.sum_congr rfl
    intro p hp
    have hd : 0 < p.1 := (Finset.mem_Ioo.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp hp).1).1).1
    rcases p with ⟨d, e⟩
    exact pairTerm_gcdTriple hd
  have hsubset : (divisorPairs Y).image gcdTriple ⊆ divisorTriples Y := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact gcdTriple_mem hp
  calc
    (∑ p ∈ divisorPairs Y, pairTerm p)
        = ∑ q ∈ (divisorPairs Y).image gcdTriple, tripleTerm q := himage
    _ ≤ ∑ q ∈ divisorTriples Y, tripleTerm q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro q _ _
      unfold tripleTerm
      positivity
    _ = ∑ g ∈ Ioo 0 (Y + 1), (((g : ℝ) ^ 2)⁻¹) * orderedPairKernel Y :=
      triple_sum_eq Y
    _ ≤ 8 := triple_reciprocal_kernel_le_eight Y

def countCommon (Y : ℕ) (p : ℕ × ℕ) : ℕ :=
  ((Ioo 0 (Y + 1)).filter (fun n => p.1 ∣ n ∧ p.2 ∣ n)).card

private theorem countCommon_eq (Y : ℕ) (p : ℕ × ℕ) :
    countCommon Y p = Y / Nat.lcm p.1 p.2 := by
  have hs : ((Ioo 0 (Y + 1)).filter (fun n => p.1 ∣ n ∧ p.2 ∣ n)) =
      (range Y.succ).filter (fun n => n ≠ 0 ∧ Nat.lcm p.1 p.2 ∣ n) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range, Nat.lcm_dvd_iff]
    omega
  unfold countCommon
  rw [hs]
  exact Nat.card_multiples' Y (Nat.lcm p.1 p.2)

/-- Pairwise divisor weights, counted over all source integers through `Y`. -/
theorem common_divisor_weight_le (Y : ℕ) :
    (∑ p ∈ divisorPairs Y, (countCommon Y p : ℝ) * (p.1 : ℝ)⁻¹) ≤ 8 * (Y : ℝ) := by
  calc
    (∑ p ∈ divisorPairs Y, (countCommon Y p : ℝ) * (p.1 : ℝ)⁻¹)
        ≤ ∑ p ∈ divisorPairs Y, (Y : ℝ) * pairTerm p := by
          apply Finset.sum_le_sum
          intro p hp
          have hd : 0 < p.1 := (Finset.mem_Ioo.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp hp).1).1).1
          have he : 0 < p.2 := (Finset.mem_Ioo.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp hp).1).2).1
          have hl : 0 < Nat.lcm p.1 p.2 := by
            exact Nat.lcm_pos hd he
          rw [countCommon_eq]
          have hcast : (((Y / Nat.lcm p.1 p.2 : ℕ) : ℝ)) ≤
              (Y : ℝ) / (Nat.lcm p.1 p.2 : ℝ) := Nat.cast_div_le
          have hdR : (0 : ℝ) < p.1 := by exact_mod_cast hd
          have hlR : (0 : ℝ) < Nat.lcm p.1 p.2 := by exact_mod_cast hl
          unfold pairTerm
          calc
            ((Y / Nat.lcm p.1 p.2 : ℕ) : ℝ) * (p.1 : ℝ)⁻¹
                ≤ ((Y : ℝ) / (Nat.lcm p.1 p.2 : ℝ)) * (p.1 : ℝ)⁻¹ :=
                  mul_le_mul_of_nonneg_right hcast (inv_nonneg.mpr hdR.le)
            _ = (Y : ℝ) * ((p.1 : ℝ) * (Nat.lcm p.1 p.2 : ℝ))⁻¹ := by
                  field_simp
    _ = (Y : ℝ) * (∑ p ∈ divisorPairs Y, pairTerm p) := by rw [mul_sum]
    _ ≤ (Y : ℝ) * 8 := by
      exact mul_le_mul_of_nonneg_left (ordered_lcm_kernel_le_eight Y) (Nat.cast_nonneg _)
    _ = 8 * (Y : ℝ) := by ring

/-- The reciprocal weight of all ordered common-divisor pairs of positive `n ≤ Y`. -/
noncomputable def sourcePairWeight (Y : ℕ) : ℝ :=
  ∑ n ∈ Ioo 0 (Y + 1), ∑ p ∈ divisorPairs Y,
    if p.1 ∣ n ∧ p.2 ∣ n then (p.1 : ℝ)⁻¹ else 0

theorem sourcePairWeight_le (Y : ℕ) : sourcePairWeight Y ≤ 8 * (Y : ℝ) := by
  unfold sourcePairWeight
  rw [Finset.sum_comm]
  calc
    (∑ p ∈ divisorPairs Y, ∑ n ∈ Ioo 0 (Y + 1),
      if p.1 ∣ n ∧ p.2 ∣ n then (p.1 : ℝ)⁻¹ else 0)
        = ∑ p ∈ divisorPairs Y, (countCommon Y p : ℝ) * (p.1 : ℝ)⁻¹ := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [← Finset.sum_filter]
          simp [countCommon]
    _ ≤ 8 * (Y : ℝ) := common_divisor_weight_le Y

end Erdos468
