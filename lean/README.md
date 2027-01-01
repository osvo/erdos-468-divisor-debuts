# Formal verification of the pointwise formula and the two witness questions

The [combined theorem](DebutAnswers.lean) is `Erdos468.all_three`. Its first clause identifies the function counting new sums with `Erdos468.Inverse.evaluate`, which uses the prime-extension tree. The other clauses negate eventual small witnesses and small witnesses outside one set of density zero. The two negative answers have earlier proofs.

The standalone files use the definitions from [Formal Conjectures 468](https://github.com/google-deepmind/formal-conjectures/blob/86e107fdc6d64f2131e0402160d17ef137b2fe4d/FormalConjectures/ErdosProblems/468.lean) and the [definitions of partial and natural density](https://github.com/google-deepmind/formal-conjectures/blob/86e107fdc6d64f2131e0402160d17ef137b2fe4d/FormalConjecturesForMathlib/Data/Set/Density.lean). Imports and metadata were adapted. Neither the open questions nor placeholder answers are imported. See [DebutBasic](DebutBasic.lean), [DebutAnswers](DebutAnswers.lean) and the [Apache 2.0 license](APACHE-2.0.txt). These files are intended for a standalone build.

## Additional declarations

| Declaration in Erdos468 | Content |
|---|---|
| `Inverse.membership` | A candidate exists exactly when some source up to the cap works. |
| `Inverse.least_witness` | The smallest retained product gives the first source. |
| `Inverse.first_spec`, `Inverse.first_missing` | A total inversion function using a factorial cap, returning 0 for missing targets. |
| `half_density_bound_468` | Among the natural numbers below X, at most X/2 have a witness at most one sixteenth of the target. |
| `densityZero_iff` | Reconciles the interval-count limit with the original density definition. |

The proof of the last two witness clauses uses finite sums with a gcd reindexing. The analytic density theorems, moment and complexity estimates, and correctness of the Python implementation are outside the formal scope.

## Build

Use Lean 4.33.1 and [mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). In a prepared mathlib checkout with its dependencies built, set `PROOFS` to the absolute path of a fresh copy of this directory. The following commands use that checkout's toolchain and the mathlib module search path.

```sh
set -eu
bin="$(lean --print-prefix)/bin"
export LEAN_PATH="$PROOFS:$(lake env printenv LEAN_PATH)"
cd "$PROOFS"
for name in DebutBasic DebutRows DebutCuts DebutRoots DebutFormula DebutTree DebutEvaluation DensityBridge DensityKernel DensityWeights DensityPairs DensityCuts DensityCounting DebutAnswers
do
    "$bin/lean" -j4 -R . --trust=0 -o "$name.olean" "$name.lean"
done
"$bin/lean" -j4 -R . --trust=0 DebutAudit.lean
"$bin/leanchecker" --fresh DebutAnswers
```

The development was built on Windows with absolute search paths and the same flags. [DebutAudit](DebutAudit.lean) inspects 95 declarations, including all the final statements. Each reported axiom set is contained in `propext`, `Classical.choice` and `Quot.sound`. The command `leanchecker --fresh DebutAnswers` completed with exit status 0. It replays the declarations, including the imported environment, in the Lean kernel. It can take considerably longer than the file builds.
