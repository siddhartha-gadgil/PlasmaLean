/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationCone

/-! # Electric observations preserve the order of parallel fields -/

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

namespace Relaxation

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}

/-- Parallel currents add constructively in this observation. -/
structure Visible (V : MaxwellGroup.State) (P : MaxwellGroup.State →L[ℝ] H) : Prop where
  nonzero : P V ≠ 0
  pair : ∀ {A B}, Along V A → Along V B → 0 ≤ ⟪P A,P B⟫
  strict : ∀ {A}, Forward V A → 0 < ⟪P V,P A⟫

theorem Visible.of_fiber {μ : Measure Space} (u : μ ≤ volume)
    (Q : MaxwellGroup.State →L[ℝ] Lp H 2 μ) (g : Fiber →L[ℝ] H)
    (h : ∀ A, ∀ᵐ z ∂μ, Q A z = g (A z)) (n : Q V ≠ 0) : Visible V Q := by
  refine ⟨n,?_,?_⟩
  · intro A B a b
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [ae_mono u a,ae_mono u b,h A,h B] with z av bv x y
    obtain ⟨s,p,v⟩ := av
    obtain ⟨t,q,w⟩ := bv
    change 0 ≤ ⟪Q A z,Q B z⟫
    rw [x,y,v,w,map_smul,map_smul,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    positivity
  intro A a
  have e : ∀ᵐ z ∂μ, ∃ s : ℝ, 0 < s ∧ Q A z = s • Q V z := by
    filter_upwards [ae_mono u a,h A,h V] with z av x y
    obtain ⟨s,p,v⟩ := av
    exact ⟨s,p,by rw [x,y,v,map_smul]⟩
  have m : 0 ≤ᵐ[μ] fun z => ⟪Q V z,Q A z⟫ := by
    filter_upwards [e] with z av
    obtain ⟨s,p,v⟩ := av
    change 0 ≤ ⟪Q V z,Q A z⟫
    rw [v,real_inner_smul_right,real_inner_self_eq_norm_sq]
    positivity
  rw [L2.inner_def]
  refine lt_of_le_of_ne (integral_nonneg_of_ae m) ?_
  intro eq
  have b := (integral_eq_zero_iff_of_nonneg_ae m (L2.integrable_inner _ _)).mp eq.symm
  apply n
  apply Lp.ext
  filter_upwards [b,e,Lp.coeFn_zero H 2 μ] with z q av f
  obtain ⟨s,p,v⟩ := av
  change ⟪Q V z,Q A z⟫ = 0 at q
  rw [v,real_inner_smul_right,mul_eq_zero,or_iff_right p.ne',inner_self_eq_zero] at q
  exact q.trans f.symm

theorem visible_project (h : project V ≠ 0) : Visible V project :=
  Visible.of_fiber le_rfl project select (fun A => select.coeFn_compLpL A) h

theorem visible_probe {e : Space} (h : Sensor.probe D e V ≠ 0) :
    Visible V (Sensor.probe D e) :=
  Visible.of_fiber Measure.restrict_le_self _ ((innerSL ℝ e).comp readE)
    (Sensor.probe_ae D e) h

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
