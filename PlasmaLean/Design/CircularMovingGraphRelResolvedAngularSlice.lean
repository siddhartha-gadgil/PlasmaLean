/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularDrag

/-! # Scattering coefficients on individual velocity fibers -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}



include l

theorem rate_slice (i : Fin 6) (z : Space) :
    Integrable (fun p => rateKernel Z q Y (unitRate i) z (i,p)) ∧
    dipoleSlope Z q Y (unitRate i) z =
      ∫ p, rateKernel Z q Y (unitRate i) z (i,p) := by
  let f := rateKernel Z q Y (unitRate i) z
  have a : Integrable f Species.μ := rateKernel_int l i z
  refine ⟨Measure.ae_count_iff.mp a.prod_right_ae i,?_⟩
  change (∫ p, f p ∂Species.μ) = _
  rw [integral_prod _ a,integral_count,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  intro j _ h
  simp [f,rateKernel,unitRate,h]

theorem rate_drag (i : Fin 6) (z : Space) (D : Matched.Seed) (a m : ℝ)
    (g : Invariant D.packet.f)
    (u : 0 < a) (p : 0 < Y.scale z) (r : 0 < m) (b : Y.current z ≠ 0)
    (e : ∀ y, rateKernel Z q Y (unitRate i) z (i,y) =
      -electricMap (drag D a (Y.scale z) m (Y.current z) y)) :
    ∃ t : ℝ, 0 < t ∧ dipoleSlope Z q Y (unitRate i) z =
      -(t • electricMap (Y.current z)) := by
  obtain ⟨v,k⟩ := rate_slice l i z
  let f := drag D a (Y.scale z) m (Y.current z)
  have hf : Integrable f := by
    refine (Species.readE.integrable_comp v.neg).congr ?_
    filter_upwards with y
    simp only [Pi.neg_apply,e,neg_neg]
    change Species.readE (Species.electric (f y)) = _
    ext i
    fin_cases i <;> simp [Species.readE,Species.electric]
  obtain ⟨t,j,h⟩ := drag_strict g u p r b hf
  refine ⟨t,j,?_⟩
  rw [k]
  simp only [e,integral_neg]
  unfold f at hf
  rw [electricMap.integral_comp_comm hf,h,map_smul]

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
