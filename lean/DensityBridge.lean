import DebutBasic

open Filter
open scoped Topology

namespace Erdos468

/-- The values with a witness at relative scale `ε`. -/
def goodSet (ε : ℝ) : Set ℕ := {N | SmallWitness N ε}

/-- Natural density zero, written directly in terms of initial intervals. -/
def densityZero (E : Set ℕ) : Prop :=
  Tendsto (fun X : ℕ => ((E ∩ Set.Iio X).ncard : ℝ) / (X : ℝ)) atTop (𝓝 0)

/-- Any uniform half-density bound contradicts a density-one eventual-witness assertion. -/
theorem half_density_obstruction (ε : ℝ)
    (hbound : ∀ X : ℕ, 2 * ((goodSet ε ∩ Set.Iio X).ncard) ≤ X) :
    ¬ ∃ E : Set ℕ, densityZero E ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → N ∉ E → SmallWitness N ε := by
  rintro ⟨E, hE, N₀, hN₀⟩
  change Tendsto (fun X : ℕ => ((E ∩ Set.Iio X).ncard : ℝ) / (X : ℝ)) atTop (𝓝 0) at hE
  have hevent : ∀ᶠ X : ℕ in atTop,
      ((E ∩ Set.Iio X).ncard : ℝ) / (X : ℝ) < (1 / 4 : ℝ) :=
    hE.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hevent
  let X : ℕ := max M (4 * N₀ + 1)
  have hXM : M ≤ X := le_max_left _ _
  have hXN : 4 * N₀ + 1 ≤ X := le_max_right _ _
  have hXpos : 0 < X := by omega
  have hEsmall : (((E ∩ Set.Iio X).ncard : ℕ) : ℝ) / (X : ℝ) < 1 / 4 := by
    exact hM X hXM
  have hcover : Set.Iio X ⊆ Set.Iio N₀ ∪ (E ∩ Set.Iio X) ∪
      (goodSet ε ∩ Set.Iio X) := by
    intro n hn
    by_cases hsmall : n < N₀
    · exact Or.inl (Or.inl hsmall)
    by_cases hnE : n ∈ E
    · exact Or.inl (Or.inr ⟨hnE, hn⟩)
    · exact Or.inr ⟨hN₀ n (Nat.le_of_not_gt hsmall) hnE, hn⟩
  have hcard : X ≤ N₀ + (E ∩ Set.Iio X).ncard + (goodSet ε ∩ Set.Iio X).ncard := by
    calc
      X = (Set.Iio X).ncard := by simp
      _ ≤ (Set.Iio N₀ ∪ (E ∩ Set.Iio X) ∪ (goodSet ε ∩ Set.Iio X)).ncard :=
        Set.ncard_le_ncard hcover (by
          apply Set.Finite.union
          · exact (Set.finite_Iio N₀).union ((Set.finite_Iio X).inter_of_right E)
          · exact (Set.finite_Iio X).inter_of_right (goodSet ε))
      _ ≤ (Set.Iio N₀).ncard + (E ∩ Set.Iio X).ncard +
          (goodSet ε ∩ Set.Iio X).ncard := by
        calc
          _ ≤ (Set.Iio N₀ ∪ (E ∩ Set.Iio X)).ncard +
              (goodSet ε ∩ Set.Iio X).ncard := Set.ncard_union_le _ _
          _ ≤ _ := Nat.add_le_add_right (Set.ncard_union_le _ _) _
      _ = _ := by simp
  have hgood := hbound X
  have hXreal : (0 : ℝ) < X := by exact_mod_cast hXpos
  have hEreal : ((E ∩ Set.Iio X).ncard : ℝ) < (X : ℝ) / 4 := by
    have := (div_lt_iff₀ hXreal).mp hEsmall
    nlinarith
  have hNreal : (N₀ : ℝ) < (X : ℝ) / 4 := by
    have hXNreal : ((4 * N₀ + 1 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXN
    norm_num at hXNreal
    nlinarith
  have hcardReal : (X : ℝ) ≤ (N₀ : ℝ) + ((E ∩ Set.Iio X).ncard : ℝ) +
      ((goodSet ε ∩ Set.Iio X).ncard : ℝ) := by exact_mod_cast hcard
  have hgoodReal : 2 * ((goodSet ε ∩ Set.Iio X).ncard : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast hgood
  linarith

/-- The same bound rules out eventual small witnesses without an exceptional set. -/
theorem half_density_refutes_eventual (ε : ℝ)
    (hbound : ∀ X : ℕ, 2 * ((goodSet ε ∩ Set.Iio X).ncard) ≤ X) :
    ¬ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → SmallWitness N ε := by
  intro h
  obtain ⟨N₀, hN₀⟩ := h
  apply half_density_obstruction ε hbound
  refine ⟨∅, ?_, N₀, ?_⟩
  · simp [densityZero]
  · intro N hle _
    exact hN₀ N hle

/-- A quantitative half-density estimate settles both FC 468 witness questions negatively. -/
theorem half_density_refutes_FC_questions (ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ X : ℕ, 2 * ((goodSet ε ∩ Set.Iio X).ncard) ≤ X) :
    (¬ ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → SmallWitness N δ) ∧
    (¬ ∃ E : Set ℕ, densityZero E ∧
      ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
        ∀ N : ℕ, N₀ ≤ N → N ∉ E → SmallWitness N δ) := by
  constructor
  · intro h
    obtain ⟨N₀, _, hN₀⟩ := h ε hε
    exact half_density_refutes_eventual ε hbound ⟨N₀, hN₀⟩
  · rintro ⟨E, hE, h⟩
    obtain ⟨N₀, _, hN₀⟩ := h ε hε
    exact half_density_obstruction ε hbound ⟨E, hE, N₀, hN₀⟩

end Erdos468
