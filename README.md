# Graphs versus Indices of One-One Reductions

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25122960.svg)](https://doi.org/10.5281/zenodo.25122960)

**[Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481)** · Research note · 12 December 2026

[Paper (PDF)](paper/main.pdf) · [TeX](paper/main.tex) · [Main theorem](lean/Separation.lean) · [Verification output](verification/lean-output.txt)

## Result

Given a program for a partial computable function, is producing the graph of
a one-one reduction to its index set as hard as producing a program for that
graph? **No.** In ordinary computable Weihrauch degree,

$$
\mathsf{IndRed} <_{\mathrm W} G \circ \mathsf{IndRed}.
$$

This answers the **second** question in [Daniel Mourad's contribution to
Dagstuhl Seminar 25131, §4.5, printed p. 143](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume15/issue03/25131/DagRep.15.3.125/DagRep.15.3.125.pdf#page=19).
It does not settle the comparison with IndProd.

For every natural number $n$, the graph task asks for the characteristic
sequence of the graph of a total computable injection $f$ satisfying

$$
\varphi_{f(e)} = \varphi_n \quad\Longleftrightarrow\quad
e \notin K,\qquad K=\{e:\varphi_e(e)\text{ halts}\}.
$$

Equality is equality of partial functions, including their domains. The
index task asks for a program computing any such characteristic sequence.
The composition is ordinary composition, not the compositional product.

**Why the distinction matters.** A single algorithm can approximate the
answer graphs bit by bit. Every limiting graph in the construction is
computable, even for an input program whose domain is finite. But no
single algorithm can change its mind finitely often on each input and
end with a correct program index. The diagonal argument preserves the
finite graph already committed whenever its opponent changes guesses.

## What is verified

The Lean theorem `D25131.strict` uses Mathlib's concrete partial-recursive
programs. Its reduction predicate `WRed` is the finite-prefix reader form
for total problems on integer inputs. Integer names are read at coordinate
zero; Baire names use the identity representation. Section 4 of the paper
gives the two directions between this definition and ordinary Type-2
oracle machines. That correspondence and the alternative graph-enumeration
conventions are mathematical arguments in the paper, not separately
mechanized translations.

| Module | Role |
| --- | --- |
| [Foundation](lean/Foundation.lean) | Partial computations, coding, fixed point, precise tasks |
| [Modes](lean/Modes.lean) | Uniform bit approximations; nonuniform computability of each row |
| [Selector](lean/Selector.lean) | Graph selector and totality of both tasks |
| [Challenge](lean/Challenge.lean) | Decidable finite extension tests and their diagonal challenge |
| [Injury](lean/Injury.lean) | Monotone commitments across restarts; no limit selector of function indices |
| [Names](lean/Names.lean) | Finite readers, execution, compilation from graph to function indices |
| [Separation](lean/Separation.lean) | Transfer of limit selectors and the strict comparison |

## Reproduce

Use Python 3, Git, Bash and Lean via elan. The toolchain is Lean 4.33.1;
the checked-in Lake manifest pins Mathlib to
`0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
sha256sum -c SHA256SUMS
python3 verification/check.py
cd lean
lake exe cache get Mathlib.Computability.PartrecCode Mathlib.Computability.Primrec.List
lake build
cd ..
bash verification/lean.sh
```

The final script compiles all seven local files into a new object directory
with warnings treated as errors. It checks thirteen axiom reports, including
the final theorem, against `[propext, Classical.choice, Quot.sound]`.
The [Python tests](verification/check.py) independently exercise finite
cases of delayed halting, changing commitments and inconsistent provisional
prefixes. They are regression tests, not a substitute for the infinite
computability proofs. [Expected Python output](verification/python-output.txt).

Build the PDF with `tectonic paper/main.tex` using a normal LaTeX bundle
and Latin Modern fonts. The note and code are distributed under the
[MIT license](LICENSE). AI tools assisted the research, writing and
formalization. See [CITATION.cff](CITATION.cff) for citation metadata.

