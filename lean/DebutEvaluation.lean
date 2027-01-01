import DebutTree
import DebutFormula

/-! Exact pointwise evaluation using the prime-extension tree. -/
namespace Erdos468.Inverse
open Finset

def candidates (X N : ℕ) : Finset ℕ :=
  (tree X (Nat.log 2 X)).biUnion fun b =>
    (masks b).biUnion fun r =>
      b.divisors.biUnion fun i =>
        b.divisors.biUnion fun j => oneRow X N b r i j

theorem candidates_eq (X N : ℕ) : candidates X N = roots X N := by
  rw [candidates, tree_eq, roots]

def evaluate (n : ℕ) : ℕ :=
  ((D n).filter (fun N => ¬ (candidates (n - 1) N).Nonempty)).card

theorem pointwise : newCount = evaluate := by
  funext n
  simp only [evaluate, candidates_eq, newCount_eq_answer, answer, fresh]

theorem membership (X N : ℕ) :
    (candidates X N).Nonempty ↔ ∃ m ≤ X, N ∈ D m := by
  rw [candidates_eq, roots_nonempty]

theorem least_witness {X N : ℕ} (h : (candidates X N).Nonempty)
    (H : Representable N) : (candidates X N).min' h = f N H := by
  have hr := (membership X N).mp h
  obtain ⟨m, hm, hN⟩ := hr
  have hf : f N H ≤ X := (Nat.find_min' H hN).trans hm
  have hmin : f N H ∈ candidates X N := by
    rw [candidates_eq]
    exact recover (Nat.find_spec H) hf (fun _ hz => Nat.find_min H hz)
  have hv := min'_mem (candidates X N) h
  exact le_antisymm (min'_le _ _ hmin)
    (Nat.find_min' H (sound (show (candidates X N).min' h ∈ roots X N by
      rwa [← candidates_eq])).1)

end Erdos468.Inverse
