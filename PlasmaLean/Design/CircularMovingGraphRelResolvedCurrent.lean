/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedCurl
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGauss

/-! # Small curl throughout the actual layers, including at the vacuum boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mollifier Pulse.Discrepancy.Exterior Pulse.Exterior
variable {τ β : ℝ} {v : Device τ β}

/-- The area estimate on the two actual sheets gives the slow spatial
scale of the smoothed field, even when the observation centre moves. -/
theorem curl_uniform (u : Traces v) :
    ∃ η C : ℝ, 0 < η ∧ ∀ {w Λ : ℝ}, 0 < w → 0 < Λ → w/Λ ≤ η →
      ∀ x, ‖fieldCurl (Traces.physical v w Λ) x‖ ≤ C/w := by
  obtain ⟨η,M,p,_,h⟩ := u.uniform
  refine ⟨η,amplitude M * tail 1,p,?_⟩
  intro w Λ pw pl j x
  have r := div_pos pw pl
  have g := (h _ ⟨r,j⟩ M le_rfl).estimate r (x:=Dilation.back Λ x)
    (s:=1) ⟨zero_lt_one,le_rfl⟩ (by simp [infDist_nonneg])
  rw [Traces.physical,scaled_curl,u.curl r,norm_smul,Real.norm_of_nonneg
    (inv_pos.mpr pl).le,le_div_iff₀ pw]
  exact le_trans (le_of_eq (by rw [div_eq_mul_inv]; ring)) g

variable {Λ w ε : ℕ → ℝ} {pw : ∀ n, 0 < w n} {pl : ∀ n, 0 < Λ n}

theorem departure_uniform (u : Traces v)
    (large : Tendsto w atTop atTop)
    (thin : Tendsto (fun n => w n / Λ n) atTop (𝓝 0))
    (lim : Tendsto ε atTop (𝓝 0)) {J : ℝ} (pj : 0 ≤ J) :
    ∃ Z : ℕ → ℝ, Tendsto Z atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ x, Departure (field v (pw n) (pl n)) x (J+ε n) (Z n) := by
  obtain ⟨η,C,p,k⟩ := curl_uniform u
  let Z (n : ℕ) := volume.real (ball (0:Space) (J+1)) *
    (‖Kirchhoff.injection‖*(C/w n))^2
  have z : Tendsto Z atTop (𝓝 0) := by
    have f := (tendsto_const_nhds (x:=C)).div_atTop large
    simpa [Z] using ((f.const_mul ‖Kirchhoff.injection‖).pow 2).const_mul
      (volume.real (ball (0:Space) (J+1)))
  refine ⟨Z,z,?_⟩
  filter_upwards [thin.eventually (gt_mem_nhds p),lim.eventually (gt_mem_nhds zero_lt_one)]
    with n e g x
  exact (departure_of_curl (a:=x)
    ((physical_smooth v (pw n) (pl n)).of_le (by simp))
    (show 0 ≤ J+1 by linarith)
    (fun y _ => k (pw n) (pl n) e.le y)
    ((field_ae v (pw n) (pl n)).mono fun _ h _ => h)).mono (by linarith)

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
