import DebutRows

/-! Recovery of both list endpoints from a first witness. -/
namespace Erdos468.Inverse
open Finset

variable {b p i j t N : ℕ}

theorem earlier_cut (hp : p.Prime) (ht : t ∣ p * b)
    (hb : b ≠ 0) (ht1 : 1 < t) (hlt : t < p) :
    prefixSum (p*b) t ∈ D b := by
  have drop : ∀ d : ℕ, 1 < d → d ≤ t → d ∣ p*b → d ∣ b := by
    intro d hd hdt hdv
    have hpd : ¬p ∣ d := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    exact (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hdv
  have heq : initialDivisors (p*b) t = initialDivisors b t := by
    ext d
    simp only [initialDivisors, mem_filter, Nat.mem_divisors]
    exact ⟨fun ⟨⟨h, _⟩, hd, hdt⟩ => ⟨⟨drop d hd hdt h, hb⟩, hd, hdt⟩,
      fun ⟨⟨h, _⟩, hd, hdt⟩ =>
        ⟨⟨dvd_mul_of_dvd_right h p, mul_ne_zero hp.ne_zero hb⟩, hd, hdt⟩⟩
  apply mem_D.mpr
  refine ⟨t, drop t ht1 le_rfl ht, hb, ht1, ?_⟩
  rw [prefixSum, prefixSum, heq]

theorem select_rows (hp : p.Prime) (hb : b ≠ 0) (ht : t ∣ p*b) (hpt : p ≤ t) :
    ∃ i ∈ b.divisors, ∃ j ∈ b.divisors, fits b p i j ∧ t = max i (p*j) := by
  let U := b.divisors.filter fun d => d ≤ t
  let V := b.divisors.filter fun d => p*d ≤ t
  have hone : 1 ∈ b.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hb⟩
  have hu : U.Nonempty := ⟨1, mem_filter.mpr ⟨hone, hp.one_lt.le.trans hpt⟩⟩
  have hv : V.Nonempty := ⟨1, mem_filter.mpr ⟨hone, by simpa using hpt⟩⟩
  let i := U.max' hu
  let j := V.max' hv
  have hi : i ∈ b.divisors ∧ i ≤ t := mem_filter.mp (U.max'_mem hu)
  have hj : j ∈ b.divisors ∧ p*j ≤ t := mem_filter.mp (V.max'_mem hv)
  refine ⟨i, hi.1, j, hj.1, ⟨?_, ?_⟩, le_antisymm ?_ (max_le hi.2 hj.2)⟩
  · intro u hub hiu
    by_contra! h
    exact hiu.not_ge (le_max' U u (mem_filter.mpr ⟨hub, h.trans hj.2⟩))
  · intro v hvb hjv
    by_contra! h
    exact hjv.not_ge (le_max' V v (mem_filter.mpr ⟨hvb, h.trans hi.2⟩))
  · by_cases hpd : p ∣ t
    · obtain ⟨v, rfl⟩ := hpd
      have hvb := Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos ht, hb⟩
      have hvj : v ≤ j := le_max' V v (mem_filter.mpr ⟨hvb, le_rfl⟩)
      exact (Nat.mul_le_mul_left p hvj).trans (le_max_right _ _)
    · have htb := Nat.mem_divisors.mpr
        ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left ht, hb⟩
      exact (le_max' U t (mem_filter.mpr ⟨htb, le_rfl⟩)).trans (le_max_left _ _)

theorem rows_realize (hp : p.Prime) (hi : i ∈ b.divisors) (hj : j ∈ b.divisors)
    (h : fits b p i j) (hs : A b p i + p * B b j = N) : N ∈ D (p*b) := by
  have hb := (Nat.mem_divisors.mp hi).2
  have hjp := Nat.pos_of_mem_divisors hj
  apply mem_D.mpr
  refine ⟨max i (p*j), ?_, mul_ne_zero hp.ne_zero hb, ?_, (rows_sum hp hb h).trans hs⟩
  · rcases le_total i (p*j) with hl | hr
    · rw [max_eq_right hl]
      exact Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hj).1
    · rw [max_eq_left hr]
      exact dvd_mul_of_dvd_right (Nat.mem_divisors.mp hi).1 p
  · exact hp.one_lt.trans_le ((Nat.le_mul_of_pos_right p hjp).trans (le_max_right _ _))

end Erdos468.Inverse
