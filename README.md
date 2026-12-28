# Simultaneous Approximation by Tensors of Bounded Flattening Rank

YURI ODAGIRI · [ORCID](https://orcid.org/0009-0001-2250-1784)

[Preprint](paper/main.pdf) · [TeX](paper/main.tex) · [Testing supplement](paper/supplement.pdf) · [Supplement source](paper/supplement.tex) · [Lean proof index](FORMALIZATION.md) · [Zenodo](https://doi.org/10.5281/zenodo.25703082) · [Hexagon](https://hexagonmath.org/2612.09302)

Can separate low-rank matrix approximations for every split of a tensor be replaced by one tensor satisfying every split at once?

For each positive integer $n$, Theorem 1.1 gives a constant $C_n>0$ and a positive integer $N_n$. Let $X$ be a unit tensor on $d$ real or complex finite-dimensional factors. If every flattening has Frobenius distance at most $\varepsilon$ to the matrices of rank at most $n$, there exists a tensor $Y$ over the same field such that

$$
\mathrm{rank}(Y_{[S]})\le n\quad\text{for every }S,\qquad
\lVert X-Y\rVert_F\le C_n\sqrt{d}\varepsilon^{1/N_n}.
$$

The constants are chosen before the number and sizes of the factors. This assertion concerns matrix ranks of bipartitions. It gives neither a CP rank bound nor an efficient reconstruction algorithm. The supplement studies how to choose logarithmically many tests in advance.

## Lean development

The [proof index](FORMALIZATION.md) links all 12 numbered results in the preprint and all 5 in the supplement to Lean. Both PDFs include tables linking directly to this version of the proofs.

| Result | Lean declarations in `SimApprox` |
|---|---|
| Theorem 1.1 for every positive rank bound | [`main_metric`](SimApprox/Main.lean#L47), [`main_real_complex`](SimApprox/Main.lean#L41) |
| Corollary 8.1 for small cuts | [`main_local`](SimApprox/Main.lean#L52) |
| Theorem S1.1 for logarithmically many tests | [`main_tests`](SimApprox/Main.lean#L57), [`main_distinct_tests`](SimApprox/Main.lean#L70) |

The [comparison target](Solution.lean) is Theorem 1.1 in the equivalent squared-error form (2). The [audit](checks/Verify.lean) checks the declarations of the full development.

Lean 4.37.1 and Mathlib revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` are pinned. From the repository root, fetch the relevant cache on first use, build the library and inspect the declaration types and axioms.

```sh
lake exe cache get SimApprox
lake build SimApprox Solution
lake env lean checks/CheckMain.lean
lake env lean checks/Verify.lean
```

## Building the preprint and supplement

Each TeX file is self-contained. Run pdfLaTeX three times on each file to resolve the references.

```sh
cd paper
for file in main supplement; do
  for pass in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode "$file.tex" || exit 1
  done
done
```

## Prior work

[Erald Cala, Theorem 2](https://doi.org/10.5281/zenodo.24980107) proves that on the complex unit ball, the distance to a single tensor satisfying all the rank constraints tends to zero with the root mean square cut error, uniformly in the number and dimensions of the factors. Our estimate gives a power of the maximum cut error with a factor $\sqrt{d}$ over both fields. For $n\ge 3$, Cala's Proposition 12 rules out exponents above $1/2$ even for four factors.

The [earlier exact rank-two paper](https://github.com/ixixi/tensor-flattening-tests) characterizes cut families over arbitrary fields. The current problem is metric and uses real or complex inner products. The manuscript contains the proof, context and references.

## Version and licenses

Preprint v1.1.1 adds the comparison with Cala's stability, testing and exponent results. The statements and Lean proofs are unchanged from [v1.1.0](https://doi.org/10.5281/zenodo.25689785), which completed the formalization. Theorem 1.1 has the same statement as in the [first version](https://doi.org/10.5281/zenodo.25686936).

The manuscripts and PDFs are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean code and project files are licensed under [Apache-2.0](LICENSE).
