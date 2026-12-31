# Simultaneous Approximation by Tensors of Bounded Flattening Rank

YURI ODAGIRI · [ORCID](https://orcid.org/0009-0001-2250-1784)

[Preprint](paper/main.pdf) · [TeX](paper/main.tex) · [Testing supplement](paper/supplement.pdf) · [Supplement source](paper/supplement.tex) · [Lean proof index](FORMALIZATION.md) · [Zenodo](https://doi.org/10.5281/zenodo.25703082) · [Hexagon](https://hexagonmath.org/2612.09302)

A tensor can have successive prefix ranks $2,1,2$ and still lie at least $1/\sqrt 2$ away from every tensor of flattening rank at most two across all cuts. Take two Bell pairs on four binary axes and normalize their product,

$$
X=\tfrac12 (|00\rangle+|11\rangle)_{12}\otimes(|00\rangle+|11\rangle)_{34}.
$$

The crossing cut $13\mid24$ gives half the $4\times4$ identity matrix. Its two smallest singular values already account for a squared error of $1/2$.

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in the preprint and its testing supplement has a Lean proof. The [proof index](FORMALIZATION.md) covers all 12 results in the preprint and all five in the supplement. No proof assumes an unproved external theorem. The [audit](checks/Verify.lean) finds no transitive axiom dependencies beyond `propext`, `Classical.choice` and `Quot.sound`.

## Can separate approximations agree?

Suppose every cut has a good approximation of rank at most $n$, chosen independently for each matrix. **How close is one tensor that meets every rank bound at once?**

[Theorem 1.1](paper/main.pdf) gives a power law. Fix an integer $n\ge1$. For a unit tensor $X$ on $d$ finite-dimensional real or complex factors, suppose every flattening is within Frobenius distance $\varepsilon$ of a matrix of rank at most $n$. There is a single tensor $Y$ over the same field with

$$
\mathrm{rank}(Y_{[S]})\le n\quad\text{for every }S,\qquad
\lVert X-Y\rVert_F\le C_n\sqrt{d}\varepsilon^{1/N_n}.
$$

The same $C_n>0$ and positive integer $N_n$ work for both fields and every number and size of factors. The proof uses commuting matrices of bounded size to reduce the remaining constraints to a fixed polynomial system. The constants are existential. The theorem gives neither a CP rank bound nor an efficient reconstruction algorithm.

## How many cuts need to be checked?

There are exponentially many bipartitions. The [testing supplement](paper/supplement.pdf) shows that a fixed list of $O_n(\log d)$ cuts suffices, chosen before seeing the tensor, the local dimensions or the field. The largest error over all cuts is at most $B_n d^{b_n}$ times the largest error on the list, with $B_n,b_n>0$ depending only on $n$.

The logarithm is necessary even for exact tests. If every local dimension is at least two and $d\ge2(\lfloor\log_2 n\rfloor+1)$, any fixed list forcing all the rank bounds needs at least $\lceil\log_2 d\rceil$ cuts. Two axes with identical membership strings would hide a Bell pair from every test.

## Lean development

The supplement derives its cut inequality from [strong subadditivity](SimApprox/Entropy/Strong.lean). Lean proves the inequality for four factors and [regroups the tensor axes](SimApprox/Entropy/Regroup.lean) to handle arbitrary pairs of cuts. Both PDFs include tables linking directly to this version of the proofs.

| Result | Lean declarations in `SimApprox` |
|---|---|
| Theorem 1.1 for every positive rank bound | [`main_metric`](SimApprox/Main.lean#L47), [`main_real_complex`](SimApprox/Main.lean#L41) |
| Corollary 8.1 for small cuts | [`main_local`](SimApprox/Main.lean#L52) |
| Theorem S1.1 for logarithmically many tests | [`main_tests`](SimApprox/Main.lean#L57), [`main_distinct_tests`](SimApprox/Main.lean#L70) |

The [comparison target](Solution.lean) is Theorem 1.1 in the equivalent squared-error form (2). The audit covers the full development.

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
