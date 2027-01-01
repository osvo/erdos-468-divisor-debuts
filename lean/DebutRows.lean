import DebutBasic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Two divisor lists. The prime being recovered may already divide the cofactor. -/

namespace Erdos468.Inverse

open Finset

/-- Largest prime divisor, with the value 1 at 1. -/
def largest (m : ℕ) : ℕ := max 1 (m.primeFactors.sup id)

def low (b r i : ℕ) : Finset ℕ :=
  b.divisors.filter fun d => 1 < d ∧ d ≤ i ∧ ¬r ∣ d

def high (b j : ℕ) : Finset ℕ :=
  b.divisors.filter fun d => d ≤ j

def A (b r i : ℕ) : ℕ := ∑ d ∈ low b r i, d

def B (b j : ℕ) : ℕ := ∑ d ∈ high b j, d

/-- The unscaled list used for cuts is the full divisor list of b.
The exclusion of multiples of p takes place in the sum A. -/
abbrev fits (b p i j : ℕ) : Prop :=
  (∀ u ∈ b.divisors, i < u → p * j < u) ∧
  (∀ v ∈ b.divisors, j < v → i < p * v)

variable {b p r i j t m : ℕ}

theorem largest_spec (hm : 1 < m) :
    (largest m).Prime ∧ largest m ∣ m := by
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hne : m.primeFactors.Nonempty :=
    ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqm, by omega⟩⟩
  let a := m.primeFactors.max' hne
  obtain ⟨ha, had, _⟩ := Nat.mem_primeFactors.mp (max'_mem _ hne)
  have he : largest m = a := by
    refine le_antisymm (max_le ha.one_lt.le ?_) ?_
    · exact Finset.sup_le_iff.mpr (fun k hk => le_max' _ k hk)
    · exact le_trans (le_sup (f := id) (max'_mem _ hne)) (le_max_right _ _)
  exact he.symm ▸ (show a.Prime ∧ a ∣ m from ⟨ha, had⟩)

theorem prime_le_largest (hp : p.Prime) (hpb : p ∣ b) (hb : b ≠ 0) :
    p ≤ largest b :=
  le_trans (le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp, hpb, hb⟩)) (le_max_right _ _)

theorem largest_le_of_dvd (hd : b ∣ m) (hm : m ≠ 0) :
    largest b ≤ largest m := by
  refine max_le (le_max_left _ _) (Finset.sup_le_iff.mpr ?_)
  intro q hq
  obtain ⟨hq', hqb, _⟩ := Nat.mem_primeFactors.mp hq
  exact prime_le_largest hq' (dvd_trans hqb hd) hm

theorem B_pos (hj : j ∈ b.divisors) : 0 < B b j :=
  sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨j, mem_filter.mpr ⟨hj, le_rfl⟩, Nat.pos_of_mem_divisors hj⟩

theorem A_no_repeat (hp : p.Prime) (h : largest b < p) (i : ℕ) :
    A b 0 i = A b p i := by
  suffices low b 0 i = low b p i by rw [A, A, this]
  ext d
  simp only [low, mem_filter]
  by_cases hd : d ∈ b.divisors
  · have hd0 := Nat.pos_of_mem_divisors hd
    have hz : ¬0 ∣ d := by simp [hd0.ne']
    obtain ⟨hdb, hb0⟩ := Nat.mem_divisors.mp hd
    have hpd : ¬p ∣ d := fun h' =>
      h.not_ge (prime_le_largest hp (dvd_trans h' hdb) hb0)
    simp [hd, hz, hpd]
  · simp [hd]

theorem rows_split (hp : p.Prime) (hb : b ≠ 0) (h : fits b p i j) :
    initialDivisors (p*b) (max i (p*j)) =
      low b p i ∪ (high b j).image (fun v => p*v) := by
  have hpb := mul_ne_zero hp.ne_zero hb
  ext d
  rw [initialDivisors, mem_filter, Nat.mem_divisors, mem_union]
  constructor
  · rintro ⟨⟨hd, _⟩, hd1, hdt⟩
    by_cases hpd : p ∣ d
    · obtain ⟨v, rfl⟩ := hpd
      have hv := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
      have hvb := Nat.mem_divisors.mpr ⟨hv, hb⟩
      refine Or.inr (mem_image.mpr ⟨v, mem_filter.mpr ⟨hvb, ?_⟩, rfl⟩)
      by_contra! hjv
      exact (max_lt (h.2 v hvb hjv) (Nat.mul_lt_mul_of_pos_left hjv hp.pos)).not_ge hdt
    · have hc : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      have hdb := Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_left hd, hb⟩
      refine Or.inl (mem_filter.mpr ⟨hdb, hd1, ?_, hpd⟩)
      by_contra! hid
      exact (max_lt hid (h.1 d hdb hid)).not_ge hdt
  · rintro (hL | hR)
    · obtain ⟨hdb, hd1, hdi, _⟩ := mem_filter.mp hL
      exact ⟨⟨dvd_mul_of_dvd_right (Nat.mem_divisors.mp hdb).1 p, hpb⟩, hd1,
        hdi.trans (le_max_left _ _)⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hR
      obtain ⟨hvb, hvj⟩ := mem_filter.mp hv
      have hpos := Nat.pos_of_mem_divisors hvb
      exact ⟨⟨Nat.mul_dvd_mul_left p (Nat.mem_divisors.mp hvb).1, hpb⟩,
        hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hpos),
        (Nat.mul_le_mul_left p hvj).trans (le_max_right _ _)⟩

theorem rows_sum (hp : p.Prime) (hb : b ≠ 0) (h : fits b p i j) :
    prefixSum (p*b) (max i (p*j)) = A b p i + p * B b j := by
  have hdis : Disjoint (low b p i) ((high b j).image (fun v => p*v)) := by
    rw [disjoint_left]
    intro d hd hd'
    obtain ⟨v, _, rfl⟩ := mem_image.mp hd'
    exact (mem_filter.mp hd).2.2.2 (dvd_mul_right p v)
  have hinj : Set.InjOn (fun v => p*v) (↑(high b j) : Set ℕ) :=
    fun _ _ _ _ he => Nat.mul_left_cancel hp.pos he
  rw [prefixSum, rows_split hp hb h, sum_union hdis, sum_image hinj, A, B, mul_sum]

end Erdos468.Inverse
