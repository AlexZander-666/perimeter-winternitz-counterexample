import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

/-!
An explicit counterexample to the lower bound in the Perimeter Winternitz
Conjecture of Berele–Catoiu, arXiv:2603.23653v1, p. 7.
The sets measured below are subsets of the original topological frontier.
-/
noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace Winternitz

abbrev Plane := WithLp 2 (ℝ × ℝ)
def pt (x y : ℝ) : Plane := WithLp.toLp 2 (x, y)

def K : Set Plane :=
  {p | 0 ≤ p.snd ∧ 10 * (p.fst - 1) ≤ p.snd ∧ p.snd ≤ 5 * p.fst}

def center (S : Set Plane) : Plane :=
  pt ((∫ p in S, p.fst) / volume.real S) ((∫ p in S, p.snd) / volume.real S)

def length (S : Set Plane) : ℝ := (μH[1] : Measure Plane).real S

def side (S : Set Plane) (a b c : ℝ) : Set Plane :=
  frontier S ∩ {p | a * p.fst + b * p.snd ≤ c}

/-- Both orientations are quantified. The cutting segment contributes no length. -/
def Claim : Prop :=
  ∀ S : Set Plane, IsCompact S → Convex ℝ S → (interior S).Nonempty →
  ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → a * (center S).fst + b * (center S).snd = c →
    (3 / 10 : ℝ) * length (frontier S) ≤ length (side S a b c)

/- The area integral over a vertical fibre is multiplication by its width. -/
def width (x : ℝ) := max (5*x - max 0 (10*(x-1))) 0

lemma fibre (x : ℝ) (f : ℝ → ℝ) :
    (∫ y : ℝ, K.indicator (fun p => f p.fst) (pt x y)) = width x * f x := by
  have h : (fun y : ℝ => K.indicator (fun p => f p.fst) (pt x y)) =
      (Icc (max 0 (10*(x-1))) (5*x)).indicator (fun _ => f x) := by
    funext y
    simp [Set.indicator, K, pt, and_assoc]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  rw [h, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc]
  rfl

lemma fibre_integral (hc : IsCompact K) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ p in K, f p.fst) = ∫ x : ℝ, width x * f x := by
  let F : Plane → ℝ := K.indicator (fun p => f p.fst)
  have hF : Integrable F volume :=
    ((hf.comp (WithLp.continuous_fst 2 ℝ ℝ)).continuousOn.integrableOn_compact
      hc).integrable_indicator hc.measurableSet
  have he : MeasurableEmbedding (@WithLp.toLp 2 (ℝ × ℝ)) :=
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding
  have hv := WithLp.volume_preserving_toLp ℝ ℝ
  have hi := (hv.integrable_comp_emb he).mpr hF
  rw [← integral_indicator hc.measurableSet, ← hv.integral_comp he F]
  rw [Measure.volume_eq_prod] at hi ⊢
  exact (integral_prod (F ∘ WithLp.toLp 2) hi).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun x => fibre x f))

lemma width_reflect (x : ℝ) : width (2 - x) = width x := by
  unfold width
  rcases le_total x 1 with h | h
  · rw [max_eq_left (show 10 * (x-1) ≤ 0 by linarith),
      max_eq_right (show 0 ≤ 10 * (2-x-1) by linarith)]
    ring_nf
  · rw [max_eq_right (show 0 ≤ 10 * (x-1) by linarith),
      max_eq_left (show 10 * (2-x-1) ≤ 0 by linarith)]
    ring_nf

lemma centered_integral (hc : IsCompact K) : (∫ p in K, p.fst - 1) = (0 : ℝ) := by
  rw [fibre_integral hc (f := fun x => x - 1) (continuous_id.sub continuous_const)]
  let g : ℝ → ℝ := fun x => width x * (x - 1)
  have h : (fun x => g (2 - x)) = fun x => -g x := by
    funext x
    simp only [g, width_reflect]
    ring
  have hi := integral_sub_left_eq_self g volume 2
  rw [h, integral_neg] at hi
  change (∫ x, g x) = 0
  linarith

lemma center_fst_of (hc : IsCompact K) (hi : (interior K).Nonempty) : (center K).fst = 1 := by
  have hp : 0 < volume.real K :=
    ENNReal.toReal_pos (volume.measure_pos_of_nonempty_interior hi).ne' hc.measure_ne_top
  have hm : IntegrableOn (fun p : Plane => p.fst) K :=
    (WithLp.continuous_fst 2 ℝ ℝ).continuousOn.integrableOn_compact hc
  have h1 : IntegrableOn (fun _ : Plane => (1 : ℝ)) K :=
    continuous_const.continuousOn.integrableOn_compact hc
  have h := centered_integral hc
  rw [integral_sub hm h1, setIntegral_const, smul_eq_mul, mul_one] at h
  exact (div_eq_one_iff_eq hp.ne').mpr (sub_eq_zero.mp h)

/- The half-plane description is bounded and has genuine interior. -/
lemma closed_K : IsClosed K := by
  have hx := WithLp.continuous_fst 2 ℝ ℝ
  have hy := WithLp.continuous_snd 2 ℝ ℝ
  exact (isClosed_le (continuous_const (y := (0:ℝ))) hy).inter
    ((isClosed_le (continuous_const.mul (hx.sub continuous_const)) hy).inter
     (isClosed_le hy (continuous_const.mul hx)))

lemma compact_K : IsCompact K := by
  have box : IsCompact (Icc (0:ℝ) 2 ×ˢ Icc (0:ℝ) 10) := isCompact_Icc.prod isCompact_Icc
  refine (box.image (WithLp.prod_continuous_toLp 2 ℝ ℝ)).of_isClosed_subset closed_K ?_
  rintro p ⟨h₀,h₁,h₂⟩
  exact ⟨(p.fst,p.snd), ⟨⟨by linarith, by linarith⟩, h₀, by linarith⟩, rfl⟩

lemma convex_K : Convex ℝ K := by
  rintro p ⟨p₀,p₁,p₂⟩ q ⟨q₀,q₁,q₂⟩ a b ha hb hab
  simp only [K, mem_ofPred_eq, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst,
    WithLp.smul_snd, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha p₀) (mul_nonneg hb q₀), ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left p₁ ha, mul_le_mul_of_nonneg_left q₁ hb, hab]
  · linarith only [mul_le_mul_of_nonneg_left p₂ ha, mul_le_mul_of_nonneg_left q₂ hb]

lemma vertical_dist (p : Plane) (h : ℝ) : dist (pt p.fst (p.snd+h)) p = |h| := by
  simp [pt, WithLp.prod_dist_eq_of_L2, Real.sqrt_sq_eq_abs]

lemma mem_interior_K (p : Plane) : p ∈ interior K ↔
    0 < p.snd ∧ 10*(p.fst-1) < p.snd ∧ p.snd < 5*p.fst := by
  constructor
  · intro hp
    obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    have h (t : ℝ) (ht : |t| < ε) := hb (show pt p.fst (p.snd+t) ∈ Metric.ball p ε from
      Metric.mem_ball.mpr ((vertical_dist p t).trans_lt ht))
    have h₁ := h (ε/2) (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have h₂ := h (-(ε/2)) (abs_lt.mpr ⟨by linarith, by linarith⟩)
    simp only [K, mem_ofPred_eq, pt, WithLp.toLp_fst, WithLp.toLp_snd] at h₁ h₂
    exact ⟨by linarith [h₂.1], by linarith [h₂.2.1], by linarith [h₁.2.2]⟩
  · have hx := WithLp.continuous_fst 2 ℝ ℝ
    have hy := WithLp.continuous_snd 2 ℝ ℝ
    have ho : IsOpen {q : Plane | 0 < q.snd ∧ 10*(q.fst-1) < q.snd ∧ q.snd < 5*q.fst} :=
      (isOpen_lt continuous_const hy).inter
        ((isOpen_lt (continuous_const.mul (hx.sub continuous_const)) hy).inter
         (isOpen_lt hy (continuous_const.mul hx)))
    exact fun hs => interior_maximal (s := K) (by
      rintro q ⟨h₁,h₂,h₃⟩
      exact ⟨h₁.le,h₂.le,h₃.le⟩) ho hs

lemma interior_K : (interior K).Nonempty := by
  refine ⟨pt 1 2, (mem_interior_K _).mpr ?_⟩
  norm_num [pt]

lemma center_fst : (center K).fst = 1 := center_fst_of compact_K interior_K

/- Each edge below spans one horizontal unit. -/
def edge (x h m : ℝ) : Set Plane :=
  {p | x ≤ p.fst ∧ p.fst ≤ x + 1 ∧ p.snd = h + m * (p.fst - x)}

lemma edge_segment (x h m : ℝ) :
    edge x h m = segment ℝ (pt x h) (pt (x+1) (h+m)) := by
  rw [segment_eq_image]
  ext p
  constructor
  · rintro ⟨hl,hr,hy⟩
    refine ⟨p.fst-x, ⟨by linarith, by linarith⟩, ?_⟩
    apply (WithLp.ext_iff 2).mpr
    apply Prod.ext
    all_goals simp [pt, smul_eq_mul, hy]
    all_goals ring
  · rintro ⟨t, ⟨ht,ht'⟩, rfl⟩
    simp only [edge, mem_ofPred_eq, pt, WithLp.add_fst, WithLp.add_snd,
      WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd, smul_eq_mul]
    exact ⟨by linarith, by linarith, by ring⟩

lemma side_left : side K 1 0 1 = edge 0 0 0 ∪ edge 0 0 5 := by
  ext p
  simp only [side, closed_K.frontier_eq, mem_inter_iff, mem_sdiff, mem_interior_K,
    mem_union, edge, mem_ofPred_eq]
  simp only [K, mem_ofPred_eq]
  grind only

lemma side_right : side K (-1) 0 (-1) = edge 1 0 10 ∪ edge 1 5 5 := by
  ext p
  simp only [side, closed_K.frontier_eq, mem_inter_iff, mem_sdiff, mem_interior_K,
    mem_union, edge, mem_ofPred_eq]
  simp only [K, mem_ofPred_eq]
  grind only

lemma whole_boundary : frontier K = side K 1 0 1 ∪ side K (-1) 0 (-1) := by
  ext p
  simp only [side, mem_union, mem_inter_iff, mem_ofPred_eq]
  grind only

lemma edge_meas (x h m : ℝ) : MeasurableSet (edge x h m) := by
  rw [edge_segment, segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).measurableSet

lemma edge_finite (x h m : ℝ) : μH[1] (edge x h m) ≠ ∞ := by
  rw [edge_segment, hausdorffMeasure_segment]
  exact edist_ne_top _ _

lemma edge_length (x h m : ℝ) : length (edge x h m) = √(1 + m^2) := by
  rw [length, Measure.real, edge_segment, hausdorffMeasure_segment, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg, WithLp.prod_dist_eq_of_L2]
  simp [pt, sq_abs]

lemma coord_ext {p q : Plane} (hx : p.fst = q.fst) (hy : p.snd = q.snd) : p = q :=
  (WithLp.ext_iff 2).mpr (Prod.ext hx hy)

lemma edge_cross {x h k m n : ℝ} (hm : m ≠ n) :
    (edge x h m ∩ edge x k n).Subsingleton := by
  rintro p ⟨⟨_,_,hp⟩,⟨_,_,hp'⟩⟩ q ⟨⟨_,_,hq⟩,⟨_,_,hq'⟩⟩
  have he : (m-n)*p.fst = (m-n)*q.fst := by linarith
  have hx := mul_left_cancel₀ (sub_ne_zero.mpr hm) he
  exact coord_ext hx (by rw [hp,hq,hx])

local instance : NullSingletonClass (μH[1] : Measure Plane) :=
  nullSingletonClass_hausdorff Plane zero_lt_one

lemma edge_pair (x h k m n : ℝ) (hm : m ≠ n) :
    length (edge x h m ∪ edge x k n) = √(1+m^2) + √(1+n^2) := by
  have hd : AEDisjoint (μH[1] : Measure Plane) (edge x h m) (edge x k n) :=
    (edge_cross hm).measure_zero _
  rw [← edge_length x h m, ← edge_length x k n]
  exact measureReal_union₀ (edge_meas x k n).nullMeasurableSet hd
    (edge_finite _ _ _) (edge_finite _ _ _)

lemma length_left : length (side K 1 0 1) = 1 + √26 := by
  rw [side_left, edge_pair 0 0 0 0 5 (by norm_num)]
  norm_num

lemma length_right : length (side K (-1) 0 (-1)) = √101 + √26 := by
  rw [side_right, edge_pair 1 0 5 10 5 (by norm_num)]
  norm_num

lemma cut_points : side K 1 0 1 ∩ side K (-1) 0 (-1) = {pt 1 0, pt 1 5} := by
  rw [side_left, side_right]
  ext p
  simp only [mem_inter_iff, mem_union, edge, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
    WithLp.ext_iff 2, Prod.ext_iff, WithLp.ofLp_fst, WithLp.ofLp_snd, pt]
  grind only

lemma sides_disjoint_ae : AEDisjoint (μH[1] : Measure Plane) (side K 1 0 1) (side K (-1) 0 (-1)) := by
  unfold AEDisjoint
  rw [cut_points]
  exact (Set.countable_singleton _ |>.insert _).measure_zero _

lemma perimeter : length (frontier K) = 1 + 2*√26 + √101 := by
  rw [whole_boundary]
  have hd := sides_disjoint_ae
  rw [side_left, side_right] at hd
  have hu := measureReal_union₀ ((edge_meas 1 0 10).union (edge_meas 1 5 5)).nullMeasurableSet hd
    (measure_union_ne_top (edge_finite 0 0 0) (edge_finite 0 0 5))
    (measure_union_ne_top (edge_finite 1 0 10) (edge_finite 1 5 5))
  rw [← side_left, ← side_right] at hu
  change length _ = length _ + length _ at hu
  rw [hu, length_left, length_right]
  ring

lemma strict_gap : 10 * (1 + √26) < 3 * (1 + 2*√26 + √101) := by
  have h : √26 < 11/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 26)]
  have k : 10 < √101 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 101), Real.sqrt_nonneg 101]
  linarith

lemma cut_through_center : (1 : ℝ) * (center K).fst + 0 * (center K).snd = 1 := by
  simp [center_fst]

lemma violates : length (side K 1 0 1) < (3/10 : ℝ) * length (frontier K) := by
  rw [length_left, perimeter]
  linarith only [strict_gap]

/-- A valid body and a single genuine line disprove the universal lower bound. -/
theorem counterexample : ¬ Claim :=
  fun h => (not_le.mpr violates)
    (h K compact_K convex_K interior_K 1 0 1 (Or.inl one_ne_zero) cut_through_center)

lemma boundary_positive : 0 < length (frontier K) := by
  rw [perimeter]
  positivity

lemma boundary_finite : μH[1] (frontier K) ≠ ∞ := by
  rw [whole_boundary, side_left, side_right]
  exact measure_union_ne_top (measure_union_ne_top (edge_finite _ _ _) (edge_finite _ _ _))
    (measure_union_ne_top (edge_finite _ _ _) (edge_finite _ _ _))

lemma ratio_lt : length (side K 1 0 1) / length (frontier K) < (3/10 : ℝ) :=
  (div_lt_iff₀ boundary_positive).mpr violates

/- A second slicing, perpendicular to the first, checks the area and the
   unused coordinate of the centroid without a triangle formula. -/
lemma horizontal_fibre (y : ℝ) (f : ℝ → ℝ) :
    (∫ x : ℝ, K.indicator (fun p => f p.snd) (pt x y)) =
      (Icc (0:ℝ) 10).indicator (fun t => (1 - t/10) * f t) y := by
  by_cases hy : y ∈ Icc (0:ℝ) 10
  · have h : (fun x : ℝ => K.indicator (fun p => f p.snd) (pt x y)) =
        (Icc (y/5) (1+y/10)).indicator (fun _ => f y) := by
      funext x
      have hm : pt x y ∈ K ↔ x ∈ Icc (y/5) (1+y/10) := by
        simp only [K, pt, mem_ofPred_eq, WithLp.toLp_fst, WithLp.toLp_snd, mem_Icc] at hy ⊢
        grind only
      by_cases hh : pt x y ∈ K
      · rw [indicator_of_mem hh, indicator_of_mem (hm.mp hh)]
        rfl
      · rw [indicator_of_notMem hh, indicator_of_notMem (mt hm.mpr hh)]
    rw [h, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
      smul_eq_mul, indicator_of_mem hy, max_eq_left (by linarith [hy.2])]
    ring
  · have h (x : ℝ) : pt x y ∉ K := by
      simp only [K, pt, mem_ofPred_eq, WithLp.toLp_fst, WithLp.toLp_snd, mem_Icc] at hy ⊢
      grind only
    simp [indicator_of_notMem hy, indicator_of_notMem (h _)]

lemma horizontal_integral {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ p in K, f p.snd) = ∫ y in (0:ℝ)..10, (1-y/10)*f y := by
  let F : Plane → ℝ := K.indicator (fun p => f p.snd)
  have hF : Integrable F volume :=
    ((hf.comp (WithLp.continuous_snd 2 ℝ ℝ)).continuousOn.integrableOn_compact
      compact_K).integrable_indicator closed_K.measurableSet
  have he : MeasurableEmbedding (@WithLp.toLp 2 (ℝ × ℝ)) :=
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding
  have hv := WithLp.volume_preserving_toLp ℝ ℝ
  have hi := (hv.integrable_comp_emb he).mpr hF
  rw [← integral_indicator closed_K.measurableSet, ← hv.integral_comp he F,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 10), ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  rw [Measure.volume_eq_prod] at hi ⊢
  exact (integral_prod_symm (F ∘ WithLp.toLp 2) hi).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun y => horizontal_fibre y f))

lemma area : volume.real K = 5 := by
  have h := horizontal_integral (f := fun _ => (1:ℝ)) continuous_const
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h
  rw [h, intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((show Continuous (fun y : ℝ => y / 10) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id]
  norm_num [smul_eq_mul]

lemma moment_y : (∫ p in K, p.snd) = 50/3 := by
  rw [horizontal_integral (f := fun y => y) continuous_id]
  have h : (fun y : ℝ => (1-y/10)*y) = fun y => y - y^2/10 := by
    funext y
    ring
  rw [h, intervalIntegral.integral_sub ((show Continuous (fun y : ℝ => y) from continuous_id).intervalIntegrable _ _)
    ((show Continuous (fun y : ℝ => y^2 / 10) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_div, integral_pow, integral_id]
  norm_num

lemma center_exact : center K = pt 1 (10/3) := by
  refine coord_ext center_fst ?_
  change (∫ p in K, p.snd) / volume.real K = 10/3
  rw [moment_y, area]
  norm_num

lemma center_interior : center K ∈ interior K := by
  rw [center_exact, mem_interior_K]
  norm_num [pt]

/-- Explicit witness with finite perimeter, interior centroid, both actual arcs
and their exact intersection. No geometric condition is left as a premise. -/
theorem witness :
    ∃ (S : Set Plane) (a b c : ℝ),
      IsCompact S ∧ Convex ℝ S ∧ (interior S).Nonempty ∧
      volume.real S = 5 ∧ center S = pt 1 (10/3) ∧ center S ∈ interior S ∧
      (a ≠ 0 ∨ b ≠ 0) ∧ a * (center S).fst + b * (center S).snd = c ∧
      0 < length (frontier S) ∧ μH[1] (frontier S) ≠ ∞ ∧
      side S a b c ∩ side S (-a) (-b) (-c) = {pt 1 0, pt 1 5} ∧
      length (side S a b c) = 1 + √26 ∧ length (side S (-a) (-b) (-c)) = √101 + √26 ∧
      length (frontier S) = 1 + 2*√26 + √101 ∧
      length (side S a b c) / length (frontier S) < 3/10 := by
  refine ⟨K, 1, 0, 1, compact_K, convex_K, interior_K, area, center_exact, center_interior,
    Or.inl one_ne_zero, cut_through_center, boundary_positive, boundary_finite, ?_, length_left,
    ?_, perimeter, ratio_lt⟩
  · simpa only [neg_zero] using cut_points
  · simpa only [neg_zero] using length_right

end Winternitz
