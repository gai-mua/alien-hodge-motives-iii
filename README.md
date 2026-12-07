<p align="center"><img src="assets/banner.png" alt="Alien Hodge Motives III"></p>

# Alien Hodge Motives III: Motivic Unification

<p align="center"><b>Polarization as compactness, the Hasse barrier, and the Grothendieck–Arthur correspondence.</b></p>

<p align="center">
<a href="https://doi.org/24789184"><img src="https://img.shields.io/badge/DOI-10.5281%2Fzenodo.24789184-1E5A88?style=flat" alt="DOI 24789184"></a>
<a href="https://hexagonmath.org/2612.00360"><img src="https://img.shields.io/badge/Hexagon-2612.00360-1E5A88?style=flat" alt="Hexagon 2612.00360"></a>
<a href="LICENSE"><img src="https://img.shields.io/badge/paper-CC%20BY%204.0-0A131E?style=flat" alt="Paper: CC BY 4.0"></a>
<a href="LICENSE-APACHE"><img src="https://img.shields.io/badge/Lean%20code-Apache%202.0-0A131E?style=flat" alt="Lean code: Apache 2.0"></a>
<img src="https://img.shields.io/badge/Lean%204-86%20theorems%2C%203%20axioms-536372?style=flat" alt="Lean 4: 86 theorems, three standard axioms">
<img src="https://img.shields.io/badge/pages-187-536372?style=flat" alt="187 pages">
<img src="https://img.shields.io/badge/version-1.0.0-536372?style=flat" alt="Version 1.0.0">
<a href="https://orcid.org/0009-0000-8718-222X"><img src="https://img.shields.io/badge/ORCID-0009--0000--8718--222X-A6CE39?style=flat" alt="ORCID 0009-0000-8718-222X"></a>
<a href="https://github.com/gai-mua/alien-hodge-motives-iii/releases/tag/v1.0.0"><img src="https://img.shields.io/badge/release-v1.0.0-0A131E?style=flat" alt="Release v1.0.0"></a>
<a href="https://grothendiecklab.com/"><img src="https://img.shields.io/badge/GAI--MUA-research-1E5A88?style=flat" alt="GAI-MUA research"></a>
</p>

## What the paper proves

Grothendieck's Hodge-type standard conjecture asks for the positivity of the intersection form on algebraic classes; in
characteristic $p$ there is no archimedean place at which a rational form can be seen to be positive. This paper
studies the space of all rational structures on the primitive Tate classes of a variety over a finite field — the
motive of the motive — and proves that it is a finite union of strata indexed by one residue class of the negative
index modulo four, determined by the finite places.

At every level the definite stratum is a finite set with a positive counting pairing and self-adjoint Hecke
operators, and the Hodge-type conjecture is exactly the statement that the point defined by algebraic cycles lies in
that stratum. No information at the finite places, rational or integral, decides positivity on blocks of rank four or
more. Given the Lefschetz conjecture, the Hodge-type conjecture is equivalent to the compactness at infinity of the
orthogonal group of the Kleiman form. The four known sources of positivity produce Cartan forms with trivial Weil
operator.

The paper constructs a universe of polarized Lefschetz objects over Milne's category of Weil numbers in which the
Hodge-type, Lefschetz and unification statements hold, and reduces them, for a variety, to the existence of algebraic
correspondences to abelian varieties or to Shimura parts — a statement of Tate type without positivity. On Shimura
varieties it proves an identity between the periodic Temperley–Lieb Gram matrix and the spin flip at every parameter,
from which non-tempered Arthur parameters give the cup forms of compact duals: failure of temperedness is the
Lefschetz decomposition. It formulates a Grothendieck–Arthur correspondence under which the Riemann hypothesis implies
the Hodge-type conjecture. The finite cores are verified in Lean 4. The standard conjectures for general varieties are
not proved.

## The results at a glance

| Result | Statement |
|---|---|
| Stratification | The space of rational structures is a finite union of strata indexed by the negative index modulo four. |
| Hasse barrier | No finite-place information, rational or integral, decides positivity on blocks of rank ≥ 4. |
| Compactness | Given Lefschetz, the Hodge-type conjecture ⇔ compactness at infinity of the Kleiman orthogonal group. |
| Universe | Polarized Lefschetz objects over Weil numbers; reduction to correspondences to abelian or Shimura parts. |
| Shimura identity | The periodic Temperley–Lieb Gram matrix equals the spin flip at every parameter. |
| Grothendieck–Arthur | RH ⇒ the Hodge-type conjecture. |
| Formal core | 86 theorems in 7 Lean files, three standard axioms only. |

## The architecture of the argument

The paper works at the level of the motive of the motive: instead of asking for a single positive form, it studies
the whole space of rational structures and the loci where the form is definite. The negative index is the invariant
that survives; its residue class modulo four indexes the strata. The finite places determine the stratification but
cannot cross the Hasse barrier into positivity. Positivity is recovered only at infinity, through compactness of a
group, and this is where the Lefschetz conjecture enters.

The Shimura-variety computation turns the abstract identity into a concrete one: the periodic Temperley–Lieb Gram
matrix of the Hecke action is the spin flip at every parameter. The fourfold over $\mathbb{Q}(\zeta_{16})^{+}$
computed in the second paper is the worked example where every object of the theory can be written down.

## What is in this repository

| Path | Contents |
|---|---|
| `paper/` | the paper as published (187 pages) |
| `lean/` | the Lean 4 companion: 86 theorems in 7 files, with `lakefile`, `run_verify.sh` |
| `computations/` | the exact computations of the paper and their outputs |
| `verification/` | the build, axiom and replay logs of the companion |
| `supplement/` | the anchor table: every Lean theorem the paper cites |
| `ledger/` | the metadata, references, statement hashes and the final lock of the frozen version |
| `README.md`, `CITATION.cff`, `LICENSE`, `LICENSE-APACHE`, `NOTICE`, `SHA256SUMS` | citation, licences, digests |

The LaTeX source is not part of this repository; it is deposited with Hexagon, which compiles the paper.

## The Lean companion

The companion formalises the finite cores of the theory: the stratification, the Hasse barrier, the Hermite barrier,
the polarization calculus, the bridge theorem, Kottwitz–Rosati, the unified Cartan form, and the Temperley–Lieb
identity. Every theorem is checked with only the three standard axioms.

```sh
cd lean
lake exe cache get
lake build
bash run_verify.sh
```

`verification/` holds the frozen logs and `LEAN.md`, the per-file theorem count with the axiom closure of each
theorem.

## Computations and verification

`computations/` contains the scripts and outputs of every exact computation: spin flips, Arthur–Lefschetz, Hasse
invariants, blocks of fourfolds, split primes, Brandt modules, even unimodular lattices, the spectrum of $G_g$, and
degenerate Lagrange–Bezout data. The outputs are frozen; the scripts recompute them.

## Reproducing the paper

Three independent checks support the claims: the Lean companion decides the finite cores; the computations
recompute every arithmetic table; the verification logs record a build in which the kernel accepts every theorem and
the axiom audit finds nothing outside `propext`, `Classical.choice` and `Quot.sound`. The final lock
`ledger/final-v1.0.0.sha256` covers 192 files of the frozen version.

## Relation to the other papers

This is the third of the Alien Hodge Motives papers. The first constructs the motive and proves the fixed-point
theorem; the second proves the Shimura-variety positivity and the fourfold; this paper abstracts the theory to
Motivic Unification; the fourth proves the standard conjectures for cubic fourfolds and Fano complete intersections in
positive characteristic. Each paper is deposited and released on its own.

## Citation

```bibtex
@misc{ahm3,
  author       = {Vincent Liu},
  title        = {Alien Hodge Motives III: Motivic Unification},
  version      = {1.0.0},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  doi          = {24789184},
  url          = {https://doi.org/24789184}
}
```

## Licence

The text of the paper is licensed under the Creative Commons Attribution 4.0 International licence (`LICENSE`). The
Lean code and the scripts are licensed under the Apache License, Version 2.0 (`LICENSE-APACHE`). Mathlib is
distributed under Apache 2.0 by its authors and is not included here.

## Authorship and the use of AI

WiseMotif.ai is an AI-native company, and the work reported here was carried out throughout with AI assistance,
including the GAI-MUA engine itself. The architecture, the ideas and the theory of the engine originate with the
author, who is responsible for the work. The work is protected by copyright.
