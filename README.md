# A counterexample to the Perimeter Winternitz Conjecture

**Bowen Zuo and Xiaojuan Luo** · East China University of Science and Technology  
Correspondence to Xiaojuan Luo, luoxj@ecust.edu.cn. Version 1.0.0.

[Read the two-page note](note.pdf) · [LaTeX source](note.tex) · [Lean proof](formal/Winternitz.lean) · [Statement checks](formal/Contract.lean)

The median from (1,0) of the triangle with other vertices (0,0) and (2,10) passes through its area centroid. The fraction of the original boundary to the left is

    (1 + √26) / (1 + 2√26 + √101) < 3/10.

This refutes the lower bounds in Theorem 1 and the final conjecture on page 7 of [Berele and Catoiu, v1, 24 March 2026](https://arxiv.org/pdf/2603.23653v1#page=7). The note also explains the overlooked corner of the normalized side region. We make no priority claim and leave the sharp universal constant open.

## What is checked

* Section 1 uses the Euclidean plane, area integrals for the centroid and one-dimensional Hausdorff measure on the original frontier. The half-plane intersection comes **after** taking the frontier. Both orientations occur among all nonzero normals. Winternitz.counterexample proves the negation of the universal inequality, with no assumptions. Canonical.Refutation expands its definitions.
* Winternitz.witness supplies the same set and line for compactness, convexity, nonempty interior, area, interior centroid, the two intersection points, the lengths and the strict ratio. Canonical.Witness restates these conditions. The concrete set K is given by y ≥ 0, y ≥ 10(x−1), y ≤ 5x. Its horizontal sections for 0 ≤ y ≤ 10 are [y/5,1+y/10], and all others are empty. It is exactly the triangle of Section 1.
* The arguments in Sections 2 and 3 are on paper. They are independent of the Lean proof. The optional arithmetic cross-checks in first.py and geometry.py use a one-direction representation inspired by [Shen, Proposition 2.3 and Section 3](https://arxiv.org/pdf/2608.06470v4) and [Nie, Section 2, equation (2)](https://github.com/GhoulRabbit/planar-convex-distance-moments/blob/af0bb37fb4fcd3c5999dd1873efd2aec5eb83cb1/paper.pdf). They compute both laws for this triangle after scaling the horizontal coordinate by 1/2. No external computational certificate or result about moments of independent pairs is needed.

## Reproduction

Use Linux, Git, Python 3.10 or later, and Lean 4.33.1 with leanchecker. The nine dependency commits are fixed in formal/lake-manifest.json. With the matching Lean toolchain on PATH, use an existing trusted cache by setting PKGS to the absolute path of its packages directory. Alternatively, with elan installed, prepare dependencies in your own copy and run from this repository root.

```sh
(cd formal && lake exe cache get)
python3 -IB verify.py test-output
```

The verifier requires a new output directory, checks dependency HEADs and tracked changes, then rebuilds the three project modules with one thread. It replays each module with leanchecker. Dependencies and their compiled cache are trusted inputs. The verifier does not rebuild Mathlib. Audit.lean prints types and transitive axioms of all 50 named declarations in Winternitz.lean. Output must match expected.txt byte for byte. The English meaning of auxiliary types is not checked mechanically. The target checks include altered threshold, chord and centroid controls that must fail at type checking. The allowed axioms are propext, Classical.choice and Quot.sound.

Run pdfLaTeX twice on note.tex to typeset the paper. The Apache 2.0 license in LICENSE covers the original code and verification tools. Copyright in the paper and its TeX source remains with the authors. Referenced works and external dependencies retain their own licenses.

Bowen Zuo provided the ideas, decisions and methods. Xiaojuan Luo supervised the research direction. AI assisted with code, verification and drafting. 由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。
