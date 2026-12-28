import Winternitz
open Set MeasureTheory MeasureTheory.Measure Winternitz
open scoped ENNReal

-- Re-express the target without Claim, side, length or center.
example : ¬ (∀ S : Set Plane, IsCompact S → Convex ℝ S → (interior S).Nonempty →
    ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    a * ((∫ p in S, p.fst) / volume.real S) +
      b * ((∫ p in S, p.snd) / volume.real S) = c →
    (3/10 : ℝ) * (μH[1] : Measure Plane).real (frontier S) ≤
      (μH[1] : Measure Plane).real (frontier S ∩ {p | a * p.fst + b * p.snd ≤ c})) :=
  Winternitz.counterexample

#print Winternitz.Claim
#print Winternitz.center
#print Winternitz.side
#print Winternitz.K
#print Winternitz.length
#check @Winternitz.Plane
#print axioms Winternitz.Plane
#check @Winternitz.pt
#print axioms Winternitz.pt
#check @Winternitz.K
#print axioms Winternitz.K
#check @Winternitz.center
#print axioms Winternitz.center
#check @Winternitz.length
#print axioms Winternitz.length
#check @Winternitz.side
#print axioms Winternitz.side
#check @Winternitz.Claim
#print axioms Winternitz.Claim
#check @Winternitz.width
#print axioms Winternitz.width
#check @Winternitz.fibre
#print axioms Winternitz.fibre
#check @Winternitz.fibre_integral
#print axioms Winternitz.fibre_integral
#check @Winternitz.width_reflect
#print axioms Winternitz.width_reflect
#check @Winternitz.centered_integral
#print axioms Winternitz.centered_integral
#check @Winternitz.center_fst_of
#print axioms Winternitz.center_fst_of
#check @Winternitz.closed_K
#print axioms Winternitz.closed_K
#check @Winternitz.compact_K
#print axioms Winternitz.compact_K
#check @Winternitz.convex_K
#print axioms Winternitz.convex_K
#check @Winternitz.vertical_dist
#print axioms Winternitz.vertical_dist
#check @Winternitz.mem_interior_K
#print axioms Winternitz.mem_interior_K
#check @Winternitz.interior_K
#print axioms Winternitz.interior_K
#check @Winternitz.center_fst
#print axioms Winternitz.center_fst
#check @Winternitz.edge
#print axioms Winternitz.edge
#check @Winternitz.edge_segment
#print axioms Winternitz.edge_segment
#check @Winternitz.side_left
#print axioms Winternitz.side_left
#check @Winternitz.side_right
#print axioms Winternitz.side_right
#check @Winternitz.whole_boundary
#print axioms Winternitz.whole_boundary
#check @Winternitz.edge_meas
#print axioms Winternitz.edge_meas
#check @Winternitz.edge_finite
#print axioms Winternitz.edge_finite
#check @Winternitz.edge_length
#print axioms Winternitz.edge_length
#check @Winternitz.coord_ext
#print axioms Winternitz.coord_ext
#check @Winternitz.edge_cross
#print axioms Winternitz.edge_cross
#check @Winternitz.edge_pair
#print axioms Winternitz.edge_pair
#check @Winternitz.length_left
#print axioms Winternitz.length_left
#check @Winternitz.length_right
#print axioms Winternitz.length_right
#check @Winternitz.cut_points
#print axioms Winternitz.cut_points
#check @Winternitz.sides_disjoint_ae
#print axioms Winternitz.sides_disjoint_ae
#check @Winternitz.perimeter
#print axioms Winternitz.perimeter
#check @Winternitz.strict_gap
#print axioms Winternitz.strict_gap
#check @Winternitz.cut_through_center
#print axioms Winternitz.cut_through_center
#check @Winternitz.violates
#print axioms Winternitz.violates
#check @Winternitz.counterexample
#print axioms Winternitz.counterexample
#check @Winternitz.boundary_positive
#print axioms Winternitz.boundary_positive
#check @Winternitz.boundary_finite
#print axioms Winternitz.boundary_finite
#check @Winternitz.ratio_lt
#print axioms Winternitz.ratio_lt
#check @Winternitz.horizontal_fibre
#print axioms Winternitz.horizontal_fibre
#check @Winternitz.horizontal_integral
#print axioms Winternitz.horizontal_integral
#check @Winternitz.area
#print axioms Winternitz.area
#check @Winternitz.moment_y
#print axioms Winternitz.moment_y
#check @Winternitz.center_exact
#print axioms Winternitz.center_exact
#check @Winternitz.center_interior
#print axioms Winternitz.center_interior
#check @Winternitz.witness
#print axioms Winternitz.witness
