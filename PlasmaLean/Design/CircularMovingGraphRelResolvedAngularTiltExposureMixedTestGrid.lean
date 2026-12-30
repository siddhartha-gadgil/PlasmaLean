/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTestSharp
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedCurrent

/-! # A bounded shift can change the leading coefficient but cannot eliminate the discrepancy -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure

namespace Mixed

variable {H J : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  {U V Z W : H} {Q : H →L[ℝ] J} {a D C : ℝ}

theorem grid_shift (Z V W : H) (Y : ℝ → H) (p : 0 < a)
    (u : ∀ s ≥ (0:ℝ), ‖Y s - ((s^2/2) • Z + s • V + W)‖ ≤ D*Real.exp (-a*s))
    {b : ℝ} (g : 0 < b) (L : ℝ) :
    ∃ η > (0:ℝ), ∀ᶠ t : ℝ in atTop, ∀ X : H, ‖X‖ ≤ L →
    ∀ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (Q : H →L[ℝ] K), ‖Q‖ ≤ 1 → b ≤ ‖Q V‖ → ∀ r : ℝ,
      ∃ s, Five t s ∧ η ≤ |‖Q (Y s + (s^2/2) • X)‖^2 - (s^4/4)*r| := by
  obtain ⟨η,e,m⟩ := five_gap (R:=‖Z‖+L) g
  have j := half_pos e
  obtain ⟨R,n⟩ := eventually_atTop.1
    ((exp_cost p D (‖Z‖+L+‖V‖+‖W‖)).eventually (gt_mem_nhds j))
  refine ⟨η/2,j,?_⟩
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop 1] with t l o
  intro X hx K _ _ Q h q r
  have d := (norm_add_le Z X).trans (add_le_add le_rfl hx)
  obtain ⟨s,k,v⟩ := m t o (Q (Z+X)) (Q V) (Q W) r ((clm_norm h _).trans d) q
  have a₀ := (k.mem o).1
  have y := o.trans a₀
  have j₀ : ‖Y s + (s^2/2) • X - ((s^2/2) • (Z+X) + s • V + W)‖ ≤ D*Real.exp (-a*s) := by
    convert u s (zero_le_one.trans y) using 2
    rw [smul_add]
    abel
  have b₀ := (cost (Z+X) V W y).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add d le_rfl) le_rfl) (sq_nonneg _))
  have f := (project_error h j₀ b₀).trans (n s (l.trans a₀)).le
  rw [map_add Q _ W,map_add Q _ (s • V),map_smul,map_smul] at f
  refine ⟨s,k,?_⟩
  have a₁ := abs_sub_le (‖(s^2/2) • Q (Z+X) + s • Q V + Q W‖^2)
    (‖Q (Y s + (s^2/2) • X)‖^2) ((s^4/4)*r)
  rw [abs_sub_comm _ (‖Q (Y s + (s^2/2) • X)‖^2)] at a₁
  linarith only [v,f,a₁]

end Mixed

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
