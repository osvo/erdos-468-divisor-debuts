# First occurrences of partial divisor sums

**Juan Camilo Osorio-Oviedo** · 1 January 2027 · AI-assisted research

[Manuscript](paper/debut.pdf) • [Lean proofs](lean/README.md) • [Review and checks](REVIEW.md)

List the divisors of an integer above 1 in increasing order and form their running sums. How many of these appear for the first time here? The three questions come from [Erdős and Graham, p. 93](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=89). Their notation differs by one from the convention in problem 1054.

At 12 the sums are 2, 5, 9, 15 and 27. The last three are new. The pointwise formula recovers a possible largest prime by a single division from two shorter divisor lists. Section 2 proves the exact formula and sublinear bounds for a query under a source cap and for a count at one index.

## Distribution

- For every fixed positive integer K, the indices with at least K new sums have positive lower natural density. The proof quantifies the dependence on K and bounds the upper tail uniformly in the sample size. Every fixed positive power of the count has bounded average, bounded away from zero for large samples.
- Let A(t) be the density of integers with divisor sum at least t times the integer. As T grows, the upper and lower densities of targets with first index at most the target divided by T are both of order A(T+1)/T.
- Including the unit, the last summand can be specified as the index divided by a fixed cofactor e. This range has positive lower density exactly for e at least 2. See Theorem 2 for the dependence on e. This and the small-ratio estimate address questions from [Chae et al., Section 8](https://github.com/antoshashakov/Principia-Math-Solutions/blob/57570ce9904c03e6c2b434380bc457b58b917cad/erdos1054/ep1054/paper/EP1054.pdf#page=39).

## Scope and priority

[An earlier solution by jackanderson123456](https://github.com/jackanderson123456/jsp000380-lean/blob/776c822cd7692465ef13142e2c92f3dcfb2a7ebb/PROOF.md) gives an exact distinct-part partition test, first-moment bounds and both negative small-witness answers. The negative answers also follow from the earlier work on problem 1054. We give an alternative, faster determination and new distribution results. The paper discusses the contributions of Plasma, vinnor, Zhang and Lopez and the analytic work of Luca and Pomerance and Chae et al.

There is no claim of priority for a pointwise criterion alone or for the negative answers. This work leaves the optimal maximal order, existence of a limiting distribution of counts and existence of the individual range densities open. The exact identity is one answer to the original open-ended count question.

## Reproduce the finite checks

Use Python 3.11 or later with the standard library. Run these commands in this directory.

```sh
python -B inverse.py 12
python -B inverse.py --cap 1000 --targets 4 10 28
python -B check_inverse.py
```

A negative answer under a cap only excludes witnesses through that cap. The Python program uses integer arithmetic. It implements the formula and does not certify the analytic arguments or their complexity.

To rebuild the PDF, run `pdflatex -no-shell-escape -halt-on-error debut.tex` three times from the paper directory. The text uses standard LaTeX packages including Latin Modern and microtype.

## Attribution

The author set the research objective and release conditions. OpenAI Codex produced the arguments, implementation, formalization and writing. Separate AI instances contributed independent checks, formal proofs and critical review. No independent human review is claimed. Third-party Lean definitions retain their attribution and [Apache license](lean/APACHE-2.0.txt). The original sources are cited in the manuscript.
