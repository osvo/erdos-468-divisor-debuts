/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- The definitions partialDensity and HasDensity below are extracted from
FormalConjecturesForMathlib/Data/Set/Density.lean at revision 86e107f.
Dependencies are replaced by Mathlib. The subsequent comparison, proof
and combined answer refer only to the definitions, not to the FC problem file. -/
import DebutEvaluation
import DensityCounting

open Filter
open scoped Topology

namespace Set

noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Erdos468

theorem densityZero_iff (E : Set ℕ) :
    densityZero E ↔ E.HasDensity 0 := by
  simp [densityZero, Set.HasDensity, Set.partialDensity]

/-- Pointwise computation, and the two negative witness answers. -/
theorem all_three :
    newCount = Inverse.evaluate ∧
    (¬ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → SmallWitness N ε) ∧
    (¬ ∃ E : Set ℕ, E.HasDensity 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
        ∀ N : ℕ, N₀ ≤ N → N ∉ E → SmallWitness N ε) := by
  simp only [← densityZero_iff]
  exact ⟨Inverse.pointwise, negative_FC_468_witness_questions⟩

end Erdos468
