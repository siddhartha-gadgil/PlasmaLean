/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapTraceCases

/-! # Blow-up at moving points of the corrected interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace PlanarCap

theorem background_bound {k : MaxwellGroup.Kernel} {r : ℝ} (a : k.UnitAt r)
    (s : r ≤ 1) {F : Space → Space} (m : MemLp F 2 volume) {y v : Space} {ε : ℝ}
    (e : ∀ x, dist y x ≤ 1 → dist v (F x) ≤ ε) :
    dist v (∫ x, k.f (y-x) • F x) ≤ ε := by
  have c : Continuous (fun x => k.f (y-x)) := k.smooth.continuous.comp
    (continuous_const.sub continuous_id)
  have b : HasCompactSupport (fun x => k.f (y-x)) := by
    apply HasCompactSupport.intro (isCompact_closedBall y 1)
    intro x h
    apply a.radius
    rw [← dist_eq_norm,dist_comm]
    exact s.trans (le_of_not_ge (mt mem_closedBall.mpr h))
  have j := c.integrable_of_hasCompactSupport b (μ:=volume)
  have i := (m.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport c b
  have w : (∫ x, k.f (y-x)) = 1 := (integral_sub_left_eq_self k.f volume y).trans a.mass
  rw [dist_eq_norm,← show (∫ x, k.f (y-x) • v) = v by rw [integral_smul_const,w,one_smul] ]
  rw [← integral_sub (j.smul_const _) i]
  refine (norm_integral_le_of_norm_le (j.mul_const ε) ?_).trans ?_
  · filter_upwards with x
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (a.pos _)]
    by_cases h : dist y x ≤ 1
    · exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact e _ h) (a.pos _)
    rw [a.radius _ (by rw [← dist_eq_norm]; exact s.trans (le_of_not_ge h)),zero_mul,zero_mul]
  rw [integral_mul_const,w,one_mul]

variable {L r : ℕ → ℝ} {y : ℕ → Space} {H : Space → Space} {z : Space}
    {k : ℕ → MaxwellGroup.Kernel} {D : ℕ → Rel.Flight.Field}

theorem incident_limit (m : MemLp H 2 volume) (p : Tendsto L atTop atTop)
    (a : Tendsto (reference L y) atTop (𝓝 z)) (c : ContinuousAt H z)
    (unit : ∀ n, (k n).UnitAt (r n)) (h : ∀ᶠ n in atTop, r n ≤ 1)
    (bg : ∀ n t x, (D n).val t x = ∫ b, (k n).f (x-b) • (H ∘ Dilation.back (L n)) b)
    (R : ℝ) : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t x, ‖x‖ ≤ R →
      dist (H z) ((D n).val t (y n + x)) < ε := by
  intro ε he
  obtain ⟨δ,hδ,j⟩ := Metric.continuousAt_iff.mp c (ε/2) (by positivity)
  have l := (tendsto_inv_atTop_zero.comp p).norm.mul_const (R+1)
  rw [norm_zero,zero_mul] at l
  filter_upwards [p.eventually (eventually_gt_atTop 0),h,
    Metric.tendsto_nhds.mp a (δ/2) (by positivity),
    l.eventually (gt_mem_nhds (by positivity : 0 < δ/2))] with n pn hn q w t x hx
  rw [bg]
  refine lt_of_le_of_lt (background_bound (unit n) hn (scaled_mem pn m) ?_) (half_lt_self he)
  intro b hb
  rw [dist_comm]
  apply le_of_lt
  apply j
  apply lt_of_le_of_lt (dist_triangle _ (reference L y n) _)
  change dist ((L n)⁻¹ • b) ((L n)⁻¹ • y n) + _ < _
  rw [dist_smul₀]
  change ‖(L n)⁻¹‖ * (R+1) < δ/2 at w
  have d : dist b (y n) ≤ R + 1 := by
    have e := dist_triangle (y n) (y n+x) b
    simp only [show dist (y n) (y n+x) = ‖x‖ by simp] at e
    rw [dist_comm]
    linarith
  linarith [mul_le_mul_of_nonneg_left d (norm_nonneg ((L n)⁻¹))]

theorem winding_limit {K : Set Space} {l : ℝ} {j : Jet K 0} {A B F E : AnglePoint → Space}
    {v : TraceVacuum l j A B F E} {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V G W : Set Space} {μ p₁ p₂ β C : ℝ} {N : ℕ}
    {mount : Fin N → Mount} {ρ : ℝ} {amp : Fin N → ℝ}
    (ok : ∀ i, LoopOK K (mount i).line) (clear : ∀ i, (mount i).Clear K ρ)
    (u : WallData v (volumeField μ (totalCurrent mount ρ amp)) μ p₁ p₂ β i o U V G W Ψ C)
    (p : Tendsto L atTop atTop) (a : Tendsto (reference L y) atTop (𝓝 z)) (hz : z ∈ K)
    (unit : ∀ n, (k n).UnitAt (r n)) (h : Tendsto r atTop (𝓝 0))
    (bg : ∀ n t x, (D n).val t x = ∫ b, (k n).f (x-b) •
      (volumeField μ (totalCurrent mount ρ amp) ∘ Dilation.back (L n)) b)
    (R : ℝ) : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t x, ‖x‖ ≤ R →
      dist (volumeField μ (totalCurrent mount ρ amp) z) ((D n).val t (y n + x)) < ε :=
  incident_limit (finite_mem ok clear μ amp) p a ((tangential u 0).1 z hz) unit
    ((h.eventually (gt_mem_nhds zero_lt_one)).mono fun _ j => j.le) bg R

end PlanarCap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
