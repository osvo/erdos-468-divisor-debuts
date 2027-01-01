# Checks and research scope

**1 January 2027.** This note records AI-assisted and computational checks. It is not an external referee decision or a claim of independent human review.

## Review of the written proof

Separate OpenAI model instances reviewed the rational-shift collision argument, the choice of cuts, and the complete mathematical draft. The complete-draft reader first derived the questions from the 1980 source and compared them with the Formal Conjectures statements. It then examined the inversion, complexity, treatment of exceptional competitors, positive-density argument, tails, references and formal scope.

A review found a missing first-order term in the expansion of the score used to select cuts. The proof now retains the factor L(2P) multiplying the harmonic term. The coefficient of log(t)/log(P) still tends to (1−λ)/η, which is strictly greater than 1. This gives the required supply of records. The paper also specifies the parts of Luca and Pomerance's lemma giving strict prime valuations and separates the zero-density range for cofactor 1.

The full-draft reviewer identified no remaining material gap. A further independent reader compared the combined Lean statement with the source and the definition of density, tested the cutoff conditions and inspected the weighted finite proof. These reviews reduce risk but cannot certify the analytic proofs.

## Checked scope

- The formula includes repeated largest prime factors. It recovers a minimum, even though it may discard representations at later sources. Zero is a sentinel for missing targets in the total Lean function.
- All 14 proof modules compiled from source with Lean 4.33.1 and `--trust=0`. The command `leanchecker --fresh DebutAnswers` replayed the combined theorem and its imports from an empty environment and returned exit status 0. The axiom audit covers 95 declarations, including the joint theorem. [Build instructions and versions](lean/README.md).
- No assertion about a limiting mean, existence of the natural densities in Theorem 2, optimal order of the maximum, novelty or catalogue status follows from Lean. Theorems 1 and 2 in the manuscript and the running-time bounds use written arguments.
- The positive-density estimate fixes the number of new values before taking the lower density. It does not provide a threshold for the first large example.

## Finite checks

The script [check_inverse.py](check_inverse.py) constructs a direct divisor sieve independently of the formula. The run returned

```text
Cofactors 403 all cuts reaching the largest prime through 10000
Caps 27 queries 307209 last cap 50000 distinct sums 42088
Individual indices through 4096 distinct sums 3642
All comparisons passed.
```

A separate reader tested every index through 1,000 and 4,969 queries at nine caps with an independently implemented sieve. Another reader tested 43,560 finite candidate comparisons and the normalized prefix-weight inequality through 120. No finite run is a premise of the proofs.

## Prior work

Section 1 of the paper identifies earlier work, including the exact partition method in JSP-000380 and both negative answers from the solution of problem 1054. The literature comparison used the original book, the Formal Conjectures statements, public papers, problem records and public code. The comparison did not identify a prior proof of the stated positive-density theorem at every fixed depth, the same quantitative tail estimates, or the two-list algorithm with the stated bounds. A search cannot establish priority.
