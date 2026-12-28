import Winternitz
open Set MeasureTheory MeasureTheory.Measure Winternitz
open scoped ENNReal

namespace Canonical

def Refutation : Prop := ¬ (∀ S : Set Plane, IsCompact S → Convex ℝ S → (interior S).Nonempty →
    ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    a * ((∫ p in S, p.fst) / volume.real S) +
      b * ((∫ p in S, p.snd) / volume.real S) = c →
    (3/10 : ℝ) * (μH[1] : Measure Plane).real (frontier S) ≤
      (μH[1] : Measure Plane).real (frontier S ∩ {p | a * p.fst + b * p.snd ≤ c}))

def Witness : Prop :=
  ∃ (S : Set Plane) (a b c : ℝ),
    IsCompact S ∧ Convex ℝ S ∧ (interior S).Nonempty ∧
    volume.real S = 5 ∧ center S = pt 1 (10/3) ∧ center S ∈ interior S ∧
    (a ≠ 0 ∨ b ≠ 0) ∧ a * (center S).fst + b * (center S).snd = c ∧
    0 < length (frontier S) ∧ μH[1] (frontier S) ≠ ∞ ∧
    side S a b c ∩ side S (-a) (-b) (-c) = {pt 1 0, pt 1 5} ∧
    length (side S a b c) = 1 + √26 ∧ length (side S (-a) (-b) (-c)) = √101 + √26 ∧
    length (frontier S) = 1 + 2*√26 + √101 ∧
    length (side S a b c) / length (frontier S) < 3/10

example : Refutation := Winternitz.counterexample
example : Witness := Winternitz.witness
end Canonical
