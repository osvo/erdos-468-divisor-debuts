/-
Copyright 2026 The Formal Conjectures Authors.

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
/- Adapted from FormalConjectures/ErdosProblems/468.lean to import
Mathlib directly, with problem metadata and the research statements omitted. -/
import Mathlib

namespace Erdos468

/-- The divisors of $n$ satisfying $1 < d \leq t$. -/
def initialDivisors (n t : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => 1 < d ∧ d ≤ t)

/-- The sum of all nonunit divisors of $n$ through $t$. -/
def prefixSum (n t : ℕ) : ℕ := ∑ d ∈ initialDivisors n t, d

/-- The nonempty initial sums of the increasing list of divisors of $n$ greater than $1$.
The divisor $n$ is included. -/
def D (n : ℕ) : Finset ℕ :=
  (n.divisors.filter (fun d => 1 < d)).image (prefixSum n)

/-- All values occurring at an index smaller than $n$. -/
def earlierValues (n : ℕ) : Finset ℕ := (Finset.range n).biUnion D

/-- The values occurring for the first time at index $n$. -/
def newValues (n : ℕ) : Finset ℕ := D n \ earlierValues n

/-- The size of $D_n \setminus \bigcup_{m<n} D_m$. -/
def newCount (n : ℕ) : ℕ := (newValues n).card

/-- A value is representable if it belongs to some $D_n$. -/
def Representable (N : ℕ) : Prop := ∃ n : ℕ, N ∈ D n

/-- The least index at which a representable value occurs.
A proof of representability is required because some values have no preimage. -/
noncomputable def f (N : ℕ) (h : Representable N) : ℕ := Nat.find h

/-- There is a preimage of $N$ at most $\varepsilon N$. -/
def SmallWitness (N : ℕ) (ε : ℝ) : Prop :=
  ∃ n : ℕ, N ∈ D n ∧ (n : ℝ) ≤ ε * (N : ℝ)

theorem mem_D {n N : ℕ} : N ∈ D n ↔
    ∃ t : ℕ, t ∣ n ∧ n ≠ 0 ∧ 1 < t ∧ prefixSum n t = N := by
  simp only [D, Finset.mem_image, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨t, ⟨⟨ht, hn⟩, hpos⟩, he⟩
    exact ⟨t, ht, hn, hpos, he⟩
  · rintro ⟨t, ht, hn, hpos, he⟩
    exact ⟨t, ⟨⟨ht, hn⟩, hpos⟩, he⟩

end Erdos468
