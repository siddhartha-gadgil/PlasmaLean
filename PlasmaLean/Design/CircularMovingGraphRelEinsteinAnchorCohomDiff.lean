/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorCohom

/-! # Linearity and secant bounds for the centered Fourier inverse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

namespace Predictor

variable {b s σ γ A B D : ℝ} {f g : Newton.Angular}

theorem coeff1_sub {u v : ℝ → ℂ} (cu : Continuous u) (cv : Continuous v) (k : ℤ) :
    coeff1 (fun x => u x - v x) k = coeff1 u k - coeff1 v k := by
  let e := fun t : ℝ => Complex.exp (-Complex.I * k * t)
  have ce : Continuous e := by unfold e; fun_prop
  simp only [coeff1,sub_mul]
  rw [intervalIntegral.integral_sub (f := fun t => u t*e t) (g := fun t => v t*e t)
    ((cu.mul ce).intervalIntegrable _ _)
    ((cv.mul ce).intervalIntegrable _ _),mul_sub]

theorem coeff2_sub (hf : StripFunction s A f) (hg : StripFunction s B g) (ps : 0 < s)
    (k : Mode) : coeff2 (fun z => f z - g z) k = coeff2 f k - coeff2 g k := by
  have row {F : Newton.Angular} {C : ℝ} (h : StripFunction s C F) :
      Continuous (fun y : ℝ => Newton.row F k.1 y) :=
    continuous_iff_continuousAt.mpr fun y =>
      (h.row_diff ps _ y (by simp [ps])).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have eq (y : ℝ) : Newton.row (fun z => f z - g z) k.1 y =
      Newton.row f k.1 y - Newton.row g k.1 y :=
    coeff1_sub ((hf.trace ps).comp (continuous_id.prodMk continuous_const))
      ((hg.trace ps).comp (continuous_id.prodMk continuous_const)) _
  unfold coeff2
  simp only [eq]
  exact coeff1_sub (row hf) (row hg) _

theorem subtract (hf : StripFunction s A f) (hg : StripFunction s B g)
    (bd : ∀ z ∈ Newton.strip s, ‖f z-g z‖ ≤ D) :
    StripFunction s D (fun z => f z - g z) :=
  ⟨fun z hz => (hf.hol z hz).sub (hg.hol z hz),bd,fun x y => by rw [hf.pa,hg.pa],
    fun x y => by rw [hf.pu,hg.pu]⟩

namespace Loss
variable (d : Loss b γ σ)
include d

theorem summable (h : StripFunction s A f) (lt : σ < s) {z : Newton.Angles}
    (hz : z ∈ Newton.strip (s-σ)) :
    Summable (fun k => invert b (coeff2 f) k * wave k z) := by
  have hs := d.step
  have ps := hs.trans lt
  have nn : 0 ≤ A := (norm_nonneg _).trans (h.bound 0 (by simp [Newton.strip,ps]))
  have dec := h.decay (r := s-σ/2) (by linarith) (by linarith)
  rw [show s-σ = s-σ/2-σ/2 by ring] at hz
  exact ((invert_decay d.pos d.unit d.good nn dec).sum (div_nonneg nn d.pos.le)
    (half_pos hs) (by linarith only [d.short]) hz).1

theorem linear (hf : StripFunction s A f) (hg : StripFunction s B g) (lt : σ < s)
    {z : Newton.Angles} (hz : z ∈ Newton.strip (s-σ)) :
    solve b (fun w => f w - g w) z = solve b f z - solve b g z := by
  have ps := d.step.trans lt
  have eq : rhs (fun w => f w - g w) = fun w => rhs f w - rhs g w := by
    funext w
    simp only [rhs,mean,coeff2_sub hf hg ps]
    ring
  have h := (centered hf ps).1
  have k := (centered hg ps).1
  unfold solve Newton.primitive Newton.series
  rw [eq,← (d.summable h lt hz).tsum_sub (d.summable k lt hz)]
  apply tsum_congr
  intro i
  simp only [invert,coeff2_sub h k ps,sub_div,sub_mul]

theorem difference (hf : StripFunction s A f) (hg : StripFunction s B g) (lt : σ < s)
    (bd : ∀ z ∈ Newton.strip s, ‖f z-g z‖ ≤ D)
    {z : Newton.Angles} (hz : z ∈ Newton.strip (s-σ)) :
    ‖solve b f z - solve b g z‖ ≤ constant γ σ * D ∧
    ‖fderiv ℂ (solve b f) z - fderiv ℂ (solve b g) z‖ ≤ constant γ σ * D := by
  have h := d.correction (subtract hf hg bd) lt
  have eq : solve b (fun w => f w - g w) =ᶠ[𝓝 z] (fun v => solve b f v - solve b g v) :=
    Filter.eventuallyEq_of_mem ((Newton.strip_open _).mem_nhds hz) (fun _ hv =>
      d.linear hf hg lt hv)
  rw [← eq.eq_of_nhds]
  refine ⟨h.1.bound z hz,?_⟩
  rw [← fderiv_fun_sub ((d.correction hf lt).1.hol z hz) ((d.correction hg lt).1.hol z hz),
    ← eq.fderiv_eq]
  exact (h.2.2 z hz).2

end Loss

end Predictor


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
