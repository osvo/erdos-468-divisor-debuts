import DebutCuts

/-! Recover a prime by one quotient. No search over unknown primes occurs. -/
namespace Erdos468.Inverse
open Finset

def cofactors (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (fun b => max 2 (largest b) * b ≤ X)

/-- A mask of zero removes no positive divisor. The other possibility handles a
repeated largest prime factor. -/
def masks (b : ℕ) : Finset ℕ := {0, largest b}

def quotient (N b r i j : ℕ) : ℕ :=
  (N - A b r i) / B b j

abbrev admissible (X N b r i j p : ℕ) : Prop :=
  Nat.Prime p ∧ p*b ≤ X ∧
  ((r = 0 ∧ largest b < p) ∨ (r = p ∧ largest b = p)) ∧
  A b r i + p * B b j = N ∧ fits b p i j

def oneRow (X N b r i j : ℕ) : Finset ℕ :=
  let p := quotient N b r i j
  if admissible X N b r i j p then {p*b} else ∅

def roots (X N : ℕ) : Finset ℕ :=
  (cofactors X).biUnion fun b =>
    (masks b).biUnion fun r =>
      b.divisors.biUnion fun i =>
        b.divisors.biUnion fun j => oneRow X N b r i j

variable {X N m b p r i j : ℕ}

theorem quotient_unique (hj : j ∈ b.divisors) (he : A b r i + p * B b j = N) :
    quotient N b r i j = p := by
  rw [quotient, ← he, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (B_pos hj)]

theorem mem_roots : m ∈ roots X N ↔
    ∃ b ∈ cofactors X, ∃ r ∈ masks b, ∃ i ∈ b.divisors, ∃ j ∈ b.divisors,
      ∃ p, admissible X N b r i j p ∧ m = p*b := by
  simp only [roots, mem_biUnion]
  constructor
  · rintro ⟨b, hb, r, hr, i, hi, j, hj, hm⟩
    refine ⟨b, hb, r, hr, i, hi, j, hj, quotient N b r i j, ?_⟩
    simp only [oneRow] at hm
    split at hm
    · exact ⟨by assumption, mem_singleton.mp hm⟩
    · exact (notMem_empty _ hm).elim
  · rintro ⟨b, hb, r, hr, i, hi, j, hj, p, h, rfl⟩
    refine ⟨b, hb, r, hr, i, hi, j, hj, ?_⟩
    simp only [oneRow, quotient_unique hj h.2.2.2.1, if_pos h, mem_singleton]

theorem sound (h : m ∈ roots X N) : N ∈ D m ∧ m ≤ X := by
  obtain ⟨b, _, r, _, i, hi, j, hj, p, ⟨hp, hX, hr, hs, hfit⟩, rfl⟩ :=
    mem_roots.mp h
  refine ⟨rows_realize hp hi hj hfit ?_, hX⟩
  rcases hr with ⟨rfl, hl⟩ | ⟨rfl, _⟩
  · rwa [A_no_repeat hp hl i] at hs
  · exact hs

theorem recover (hN : N ∈ D m) (hX : m ≤ X)
    (hmin : ∀ z : ℕ, z < m → N ∉ D z) : m ∈ roots X N := by
  obtain ⟨t, ht, hm, ht1, hval⟩ := mem_D.mp hN
  have hm1 : 1 < m := ht1.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) ht)
  obtain ⟨hp, hpm⟩ := largest_spec hm1
  generalize he : largest m = p at hp hpm
  obtain ⟨b, rfl⟩ := hpm
  have hb : b ≠ 0 := right_ne_zero_of_mul hm
  have hbp : b ∣ p*b := dvd_mul_left b p
  have hlt : b < p*b := by
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hb)
  have htop : largest b ≤ p := (largest_le_of_dvd hbp hm).trans he.le
  have hco : b ∈ cofactors X := by
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hb, hlt.le.trans hX⟩,
      (Nat.mul_le_mul_right b (max_le hp.two_le htop)).trans hX⟩
  have hpt : p ≤ t := by
    by_contra! h
    exact hmin b hlt (hval ▸ earlier_cut hp ht hb ht1 h)
  obtain ⟨i, hi, j, hj, hfit, ht'⟩ := select_rows hp hb ht hpt
  rw [ht', rows_sum hp hb hfit] at hval
  apply mem_roots.mpr
  rcases htop.eq_or_lt with heq | hl
  · refine ⟨b, hco, p, ?_, i, hi, j, hj, p, ⟨hp, hX, Or.inr ⟨rfl, heq⟩, hval, hfit⟩, rfl⟩
    simp [masks, heq]
  · refine ⟨b, hco, 0, by simp [masks], i, hi, j, hj, p,
      ⟨hp, hX, Or.inl ⟨rfl, hl⟩, ?_, hfit⟩, rfl⟩
    rwa [A_no_repeat hp hl i]

end Erdos468.Inverse
