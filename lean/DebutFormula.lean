import DebutRoots
import Mathlib.Data.Nat.Factorial.Basic

namespace Erdos468.Inverse
open Finset
variable {n m N X : ℕ}

/-- The cap test works even for inputs that never occur. -/
theorem roots_nonempty : (roots X N).Nonempty ↔ ∃ m ≤ X, N ∈ D m := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, (sound hm).2, (sound hm).1⟩
  · rintro ⟨m, hm, hN⟩
    let H : Representable N := ⟨m, hN⟩
    exact ⟨f N H, recover (Nat.find_spec H) ((Nat.find_min' H hN).trans hm)
      (fun _ hz => Nat.find_min H hz)⟩

def firstUpTo (X N : ℕ) : ℕ :=
  if h : (roots X N).Nonempty then (roots X N).min' h else 0

theorem firstUpTo_spec (H : Representable N) (h : f N H ≤ X) :
    firstUpTo X N = f N H := by
  have hm : f N H ∈ roots X N :=
    recover (Nat.find_spec H) h (fun _ hz => Nat.find_min H hz)
  have hn : (roots X N).Nonempty := ⟨_, hm⟩
  rw [firstUpTo, dif_pos hn]
  exact le_antisymm (min'_le _ _ hm) (Nat.find_min' H (sound (min'_mem _ hn)).1)

/-- A universal cap, used only to give a total function. Doubling the cap is
preferable in computations on represented inputs. -/
theorem factorial_cap (H : Representable N) : f N H ≤ N.factorial := by
  obtain ⟨m, hm⟩ := H
  obtain ⟨t, ht, hm0, ht1, hv⟩ := mem_D.mp hm
  have htmem : t ∈ initialDivisors m t :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ht, hm0⟩, ht1, le_rfl⟩
  have htN : t ≤ N := by
    rw [← hv, prefixSum]
    exact single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) htmem
  let g := m.gcd N.factorial
  have hg : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hm0)).ne'
  have ha : initialDivisors g t = initialDivisors m t := by
    ext d
    simp only [initialDivisors, mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, hd1, hd2⟩
      exact ⟨⟨dvd_trans hd (Nat.gcd_dvd_left _ _), hm0⟩, hd1, hd2⟩
    · rintro ⟨⟨hd, _⟩, hd1, hd2⟩
      exact ⟨⟨Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (hd2.trans htN)), hg⟩, hd1, hd2⟩
  have hNg : N ∈ D g := by
    refine mem_D.mpr ⟨t, Nat.dvd_gcd ht (Nat.dvd_factorial (by omega) htN), hg, ht1, ?_⟩
    rw [prefixSum, ha]
    exact hv
  exact (Nat.find_min' (show Representable N from ⟨m, hm⟩) hNg).trans
    (Nat.gcd_le_right m (Nat.factorial_pos N))

def first (N : ℕ) : ℕ := firstUpTo N.factorial N

theorem first_spec (H : Representable N) : first N = f N H :=
  firstUpTo_spec H (factorial_cap H)

theorem first_missing (H : ¬ Representable N) : first N = 0 := by
  have h : ¬(roots N.factorial N).Nonempty := by
    intro hr
    obtain ⟨m, _, hm⟩ := roots_nonempty.mp hr
    exact H ⟨m, hm⟩
  rw [first, firstUpTo, dif_neg h]

theorem earlier_iff : N ∈ earlierValues n ↔ (roots (n - 1) N).Nonempty := by
  rw [earlierValues, mem_biUnion, roots_nonempty]
  simp only [mem_range]
  constructor
  · rintro ⟨m, hm, hN⟩
    exact ⟨m, by omega, hN⟩
  · rintro ⟨m, hm, hN⟩
    obtain ⟨_, _, hm0, _⟩ := mem_D.mp hN
    exact ⟨m, by omega, hN⟩

/-- Only the prefixes at the queried index are needed as inputs. -/
def fresh (n : ℕ) : Finset ℕ :=
  (D n).filter (fun N => ¬(roots (n - 1) N).Nonempty)

theorem fresh_eq (n : ℕ) : fresh n = newValues n := by
  ext N
  simp only [fresh, mem_filter, newValues, mem_sdiff, earlier_iff]

def answer (n : ℕ) : ℕ := (fresh n).card

theorem newCount_eq_answer : newCount = answer := by
  funext n
  rw [answer, fresh_eq, newCount]

end Erdos468.Inverse
