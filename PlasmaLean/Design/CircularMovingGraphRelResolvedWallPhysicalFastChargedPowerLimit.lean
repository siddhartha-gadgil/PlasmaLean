/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedPower

/-! # The charged high-rate limit preserves all continuous local fusion moments -/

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
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Charged

theorem Controlled.moment (c : Controlled d L hi) (h : Chamber d L hi)
    (f : L ≤ F) (y : Isotropic d L hi Y)
    {g : Species.Momentum → ℝ} (l : Continuous g)
    (p : s ∈ Ioo (0:ℝ) 10) (e : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc s (10:ℝ),
      ∀ U : Total, ⇑U =ᵐ[Species.ν] ⇑(Y t) →
        let diff := fun z => powerTest v.a.p b.P g (r.cells t z) -
          powerTest v.a.p b.P g (atPoint U z)
        MemLp diff 2 volume ∧ (∫ z, diff z ^ 2) ≤ η ^ 2 := by
  obtain ⟨w,m,i⟩ := power_detector b.P l
  let C := ∫ x, (w x)^2 ∂Species.μ
  have q : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  let δ := η/(Real.sqrt C+1)
  have u : 0 < δ := by unfold δ; positivity
  have o : δ^2*C ≤ η^2 := by
    rw [← Real.sq_sqrt q,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) u.le).trans_eq
      (div_mul_cancel₀ η (by positivity))

  obtain ⟨H,j,k⟩ := c.fusion h f y p u
  refine ⟨H,j,?_⟩
  intro α n d K r t ht U eqU
  have tp : t ∈ Ioc (0:ℝ) 10 := ⟨p.1.trans_le ht.1,ht.2⟩
  obtain ⟨V,a,X,Z,m₁,g₀⟩ := k α n d r t ht
  obtain ⟨T,t₀,tr⟩ := h.total y tp
  have e₁ : V = U := Lp.ext (a.trans eqU.symm)
  have e₂ : T = U := Lp.ext (t₀.trans eqU.symm)
  subst V
  subst T
  have h₀ := h.eligible y (Ioc_subset_Icc_self tp) eqU tr
  have eq : Charged.moment (X-Z) w =ᵐ[volume] fun z => powerTest v.a.p b.P g (r.cells t z) -
      powerTest v.a.p b.P g (atPoint U z) := by
    filter_upwards [g₀,h₀] with z p u
    apply i (r.traces.fuel t z) u.2.1 v.a.p (fun y => (X-Z) (z,y))
    filter_upwards [p] with y h
    rw [Pi.sub_apply,h.1,h.2]
  obtain ⟨q,w⟩ := moment_bound m₁ m
  refine ⟨q.ae_eq eq,?_⟩
  exact (integral_congr_ae (eq.symm.pow_const 2)).trans_le (w.trans o)

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
