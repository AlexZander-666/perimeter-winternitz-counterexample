**Software and paper · v1.0.0**

# A counterexample to the Perimeter Winternitz Conjecture

Bowen Zuo and Xiaojuan Luo · East China University of Science and Technology  
Version 1.0.0 · [Paper](https://github.com/AlexZander-666/perimeter-winternitz-counterexample/blob/2852bd855d16bcd734001d83307686ae4dd909cc/note.pdf) · [TeX](https://github.com/AlexZander-666/perimeter-winternitz-counterexample/blob/2852bd855d16bcd734001d83307686ae4dd909cc/note.tex)

There is a compact convex body with nonempty interior in the Euclidean plane and a line through its area centroid such that a closed half-plane bounded by this line contains less than 3/10 of the original perimeter. A triangle of area 5 gives the fraction (1 + sqrt(26))/(1 + 2 sqrt(26) + sqrt(101)).

The median joins (1,0) to (1,5). This refutes the lower bound in Theorem 1 and the concluding conjecture of [Berele and Catoiu, v1](https://arxiv.org/pdf/2603.23653v1#page=7). The best universal lower bound is left open.

* [Lean source S](https://github.com/AlexZander-666/perimeter-winternitz-counterexample/blob/2852bd855d16bcd734001d83307686ae4dd909cc/formal/Winternitz.lean) proves the negation in `Winternitz.counterexample` and records the geometric data in `Winternitz.witness`.
* [Contract](https://github.com/AlexZander-666/perimeter-winternitz-counterexample/blob/2852bd855d16bcd734001d83307686ae4dd909cc/formal/Contract.lean) checks `Canonical.Refutation` and `Canonical.Witness`. Only Section 1 is formalized.
* [Verification V](https://github.com/AlexZander-666/perimeter-winternitz-counterexample/blob/2f01198e47f94135de130eef39820c9877ddc829/verification/run.json) records a clean build of S. See the [type and axiom output](https://github.com/AlexZander-666/perimeter-winternitz-counterexample/blob/2f01198e47f94135de130eef39820c9877ddc829/verification/Audit.log), [module replays](https://github.com/AlexZander-666/perimeter-winternitz-counterexample/blob/2f01198e47f94135de130eef39820c9877ddc829/verification/kernel.log) and [reproduction steps](https://github.com/AlexZander-666/perimeter-winternitz-counterexample/blob/2852bd855d16bcd734001d83307686ae4dd909cc/README.md).

The code is licensed under Apache 2.0. The authors retain copyright in the paper. Bowen Zuo provided the ideas, decisions and methods. AI assisted with code, verification and drafting.
