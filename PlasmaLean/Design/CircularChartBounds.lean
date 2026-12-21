/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMagneticTwist

/-! # Comparison and drift of the magnetic chart energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Real Rotation Set Harmonic Axis Filter Control Asymptotics
open scoped Topology

private theorem energy_bounds {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (z : Plane) :
    min (B/A) (A/B) / 2 * ‖z‖^2 ≤ energy A B z ∧
      energy A B z ≤ ((B/A + A/B)/2)*‖z‖^2 := by
  have x : z.1^2 ≤ ‖z‖^2 := by
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le z) 2
  have y : z.2^2 ≤ ‖z‖^2 := by
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) 2
  have xy : ‖z‖^2 ≤ z.1^2 + z.2^2 := by
    rw [Prod.norm_def]
    rcases max_choice ‖z.1‖ ‖z.2‖ with h|h <;>
      rw [h,Real.norm_eq_abs,sq_abs] <;> nlinarith
  unfold energy ellipseDot
  constructor
  · have h := mul_le_mul_of_nonneg_left xy (by positivity : 0 ≤ min (B/A) (A/B))
    linarith [mul_le_mul_of_nonneg_right (min_le_left (B/A) (A/B)) (sq_nonneg z.1),
      mul_le_mul_of_nonneg_right (min_le_right (B/A) (A/B)) (sq_nonneg z.2)]
  · linarith [mul_le_mul_of_nonneg_left x (by positivity : 0 ≤ B/A),
      mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ A/B)]

/-- Near the origin the chart energy is bounded above and below by
positive multiples of the squared section norm. -/
theorem chart_bounds {A B : ℝ} {Q H : Plane → Plane} (hA : 0 < A) (hB : 0 < B)
    (hq : QuadraticMap Q) (ch : CubicMap H) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ z in 𝓝 (0:Plane),
      c*‖z‖^2 ≤ chartEnergy Q H A B z ∧ chartEnergy Q H A B z ≤ C*‖z‖^2 := by
  refine ⟨min (B/A) (A/B)/8, 2*(B/A+A/B), by positivity, by positivity, ?_⟩
  have hs := (chart_strict hq ch).hasFDerivAt.isLittleO.bound (by norm_num : (0:ℝ)<1/2)
  filter_upwards [hs] with z hz
  rw [chart_zero hq ch,sub_zero,sub_zero] at hz
  have h : |‖chart Q H z‖ - ‖z‖| ≤ 1/2*‖z‖ :=
    (abs_norm_sub_norm_le _ _).trans hz
  have lo : ‖z‖/2 ≤ ‖chart Q H z‖ := by linarith [(abs_le.mp h).1]
  have hi : ‖chart Q H z‖ ≤ 2*‖z‖ := by linarith [(abs_le.mp h).2,norm_nonneg z]
  obtain ⟨a,b⟩ := energy_bounds hA hB (chart Q H z)
  unfold chartEnergy
  constructor
  · apply le_trans _ a
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lo 2)
      (by positivity : 0 ≤ min (B/A) (A/B))]
  · apply le_trans b
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hi 2)
      (by positivity : 0 ≤ B/A+A/B)]

private theorem ellipse_lower {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (α : ℝ) :
    A*B/(B/A+A/B) ≤ ‖ellipse A B α‖^2 := by
  have he : energy A B (ellipse A B α) = A*B/2 := by
    simp only [energy,ellipseDot,ellipse,ellipseX,ellipseY]
    field_simp
    rw [add_comm,sin_sq_add_cos_sq]
  have h := (energy_bounds hA hB (ellipse A B α)).2
  rw [he] at h
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

/-- Vanishing radial coefficient yields a little-o fourth-order energy
change in the original plane, uniformly over all launch angles. -/
theorem tiny_drift {p : Poly} {g : Flow p (2*π)} {A B τ : ℝ} {Q H : Plane → Plane}
    (h : g.UniformTurn Q H A B τ 0) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) :
    (fun z => chartEnergy Q H A B (g.returnMap z) - chartEnergy Q H A B z)
      =o[𝓝 (0:Plane)] (fun z => ‖z‖^4) := by
  rw [isLittleO_iff]
  intro ε hε
  let m := A*B/(B/A+A/B)
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (h (ε*m^2) (by positivity)))
  filter_upwards [eventually_nhdsWithin_iff.mp (ellipse_radius hA hB δ hd)] with z hz
  by_cases hn : z = 0
  · have r0 : g.returnMap 0 = 0 := g.zero _ ⟨neg_le_self (by positivity),le_rfl⟩
    simp [hn,r0]
  obtain ⟨e,α,he,ed,rfl⟩ := hz hn
  have b := (hδ (y := e) (by simpa [Real.dist_eq,abs_of_pos he] using ed)
    (show e ≠ 0 from he.ne') α).2.2
  let z := ellipse A B α
  have eq : g.radialShift Q H A B z e =
      chartEnergy Q H A B (g.returnMap (e • z)) - chartEnergy Q H A B (e • z) := by
    unfold radialShift chartEnergy energy prediction
    rw [ellipse_invariant A B ha hb]
    rfl
  rw [eq,sub_zero,abs_div,abs_of_pos (by positivity : 0 < e^4)] at b
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖e • z‖^4)]
  apply le_trans ((div_lt_iff₀ (by positivity : 0 < e^4)).mp b).le
  have hm' : m^2 ≤ (‖z‖^2)^2 := pow_le_pow_left₀ hm.le (ellipse_lower hA hB α) 2
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
  calc
    ε*m^2*e^4 ≤ ε*(‖z‖^2)^2*e^4 := by gcongr
    _ = ε*(e*‖z‖)^4 := by ring

end PlasmaLean.Circular.Construction.Flow
