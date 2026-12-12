# Graphs versus Indices of One-One Reductions

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25124816.svg)](https://doi.org/10.5281/zenodo.25124816)

**[Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481)** · Research note · Version 1.1.0 · 12 December 2026

[Combined paper (PDF)](paper/main.pdf) · [TeX](paper/main.tex) · [First comparison](lean/ProductiveEquivalence.lean) · [Second comparison](lean/Separation.lean) · [Lean output](verification/lean-output.txt)

## Two graph conversions and a separation

This note answers the two questions in [Daniel Mourad’s contribution to Dagstuhl Seminar 25131, §4.5, printed p. 143](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume15/issue03/25131/DagRep.15.3.125/DagRep.15.3.125.pdf#page=19) under the productive-function convention below.

$$
\mathsf{IndProd}\equiv_{\mathrm{sW}}\mathsf{IndRed}
<_{\mathrm W} G\circ\mathsf{IndRed}.
$$

* **First question: yes.** The two graphs are strongly Weihrauch equivalent. In both directions the input program is passed through unchanged, and the output conversion uses only the answer graph. The report already states the ordinary reduction from IndRed to IndProd.
* **Second question: no.** A program for the reduction graph is strictly harder to obtain than the graph itself, even for ordinary computable Weihrauch reducibility. This is the theorem of the first edition, retained unchanged.

### Definitions

Write $W_e=\operatorname{dom}(\varphi_e)$, $K=\{e:e\in W_e\}$, and $I_n=\{j:\varphi_j=\varphi_n\}$, with equality including domains. For input $n$:

* **IndRed** returns the characteristic graph of a total computable injection $f$ with $f(e)\in I_n$ exactly when $e\notin K$.
* **IndProd** returns the characteristic graph of a total computable function $u$ with $u(e)\in I_n\setminus W_e$ whenever $W_e\subseteq I_n$.
* **$G\circ\mathsf{IndRed}$** returns a program index for such a reduction graph. This is ordinary composition.

The report says “graph of a productive set.” We interpret that phrase as the graph of a **productive function**, the witness of productivity in Myhill’s theorem. The total convention is [Gallier–Quaintance, Definition 5.1](https://www.cis.upenn.edu/~cis2620/notes/tcbook-u-comp.pdf#page=137). A productive set itself is not computable, whereas the report applies $G$ to computable sets. The proof works also if the productive function must be injective, or may be partial with **computable characteristic graph**. It does not identify an arbitrary enumeration of a partial graph with its characteristic function.

### Why a graph is enough

Given $f$ and a row $e$, let $D(e,y)$ be injective padding preserving the program at $y$. Compile $z=Z(e,h)$ so that $z$ halts on itself exactly when $\varphi_h(z)$ produces a value $y$ with $D(e,y)\in W_e$. Dovetail all candidates until one satisfies $\varphi_h(z)=f(z)=y$. A program for $f$ exists, so a match must occur. The matching program need not agree with $f$ anywhere else. Return $u(e)=D(e,y)$. Then $u(e)\in I_n$ exactly when $u(e)\notin W_e$, a stronger property than required.

The index separation uses a different idea: the answer graphs admit a uniform pointwise limit selector, but a finite-injury construction rules out any uniform limit selector of indices.

### What is checked

| Lean module | Role |
| --- | --- |
| [Productive](lean/Productive.lean) | Graph conventions, injective padding, trigger and singleton programs |
| [MatchingReader](lean/MatchingReader.lean) | Total finite-prefix tests, bounded use, computability and stability of each output row |
| [ProductiveEquivalence](lean/ProductiveEquivalence.lean) | Both input-blind graph conversions and ordinary equivalence |
| [Foundation](lean/Foundation.lean), [Names](lean/Names.lean) | Partial-recursive programs, discrete names and finite readers |
| [Modes](lean/Modes.lean), [Selector](lean/Selector.lean) | Pointwise approximations with computable limiting graphs |
| [Challenge](lean/Challenge.lean), [Injury](lean/Injury.lean) | Diagonal test and monotone commitments across changes of guess |
| [Separation](lean/Separation.lean) | Limit-selector transfer and strict separation |

The Lean statements use characteristic graphs. Paper §5 explains the translation to ordinary Type-2 oracle machines and the alternative enumeration convention for total functions. Those translations are not independently mechanized.

### Reproduce

Use Python 3, Git, Bash, and Lean via elan. Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` are pinned.

```sh
sha256sum -c SHA256SUMS
python3 verification/check.py
python3 verification/local_matches.py
cd lean
lake exe cache get Mathlib.Computability.PartrecCode Mathlib.Computability.Primrec.List
lake build
cd ..
bash verification/lean.sh
```

The last script builds all ten local modules into a fresh directory, treats warnings as errors, and checks 25 axiom reports against the three standard axioms. The [original checks](verification/check.py) and [local-match checks](verification/local_matches.py) are exact finite regression tests, not substitutes for the proofs. The paper builds with Tectonic and Latin Modern fonts.

### Earlier edition

**Version 1.0.0 only:** [Zenodo DOI 10.5281/zenodo.25122960](https://doi.org/10.5281/zenodo.25122960) · [Original PDF](paper/v1.0.0/main.pdf) · [Original TeX](paper/v1.0.0/main.tex) · [Original repository snapshot](https://github.com/zianyan233/weihrauch-index-set-separation/tree/c020e5ca5085b66fd319129f9be497b203de958e)

That archive covers the second question, not the new first-question proof. Version 1.1.0 adds three Lean files and a combined paper. The original seven Lean files are byte-identical.

The note and code are distributed under the [MIT license](LICENSE). AI tools assisted the analysis, writing, and formalization. See [CITATION.cff](CITATION.cff).
