/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOpeningLaw
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnSeed
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCurve

/-! # The entire initial spin correction vanishes outside the preparation set -/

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


/-- Off the launch correction, every momentum sphere already carries
isotropic data. The result is exact for all times and angular rates. -/
theorem spin_off (d : Loaded b W S w Λ) {m : Space} (h : m ∉ expand Λ W)
    (p : Species.Momentum) (α : Fin 6 → ℝ) (t : ℝ) :
    spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t (m,p) =
      radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) (m,p) := by
  have g : Pure .scalar
      (fun q => distribution x (LaunchStress.step v (Λ⁻¹ • m)) (p.1,q)) := by
    have a := (pure_const (LaunchStress.step v (Λ⁻¹ • m))).weight (Angular.packets x p.1)
    convert a using 1
    funext q
    rw [Pi.mul_apply,distribution,mul_comm]
  rw [spin,angular_formula]
  unfold radialSeed piece
  simp [d.initial.exact_off m h,g.project]

/-- An initial-layer comparison with the actual limiting profile.
No large-rate hypothesis enters this short-time estimate. -/
theorem Chamber.opening_window (h : Chamber d L hi)
    (y : Isotropic d L hi Y) (e : 0 < η) :
    ∃ s ∈ Ioo (0:ℝ) 10, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc 0 s, ∃ f : Species.Phase → ℝ,
        Bound ((f - ⇑(Y t)) - (spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t -
          radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))))) η ∧
        ∀ᵐ x, ∀ᵐ z ∂Species.μ, f (x,z) = r.cells t x z := by
  obtain ⟨T,p,C,q,o⟩ := h.opening
  obtain ⟨δ,l,g⟩ := Metric.continuousWithinAt_iff.mp
    (y.continuous 0 (left_mem_Icc.mpr (by norm_num))) (η/2) (half_pos e)
  let s := min T (min (δ/2) (η/2/C))
  have st : s ≤ T := min_le_left ..
  have i : s ≤ δ/2 := (min_le_right ..).trans (min_le_left ..)
  have j : s ≤ η/2/C := (min_le_right ..).trans (min_le_right ..)
  have ps : 0 < s := lt_min p.1 (lt_min (half_pos l) (by positivity))
  have ls : s < 10 := (st.trans p.2).trans_lt (by norm_num)
  refine ⟨s,⟨ps,ls⟩,?_⟩
  intro α a K r t ht
  obtain ⟨f,b,m⟩ := o α a r t (Icc_subset_Icc_right st ht)
  have d₁ : dist t 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact (ht.2.trans i).trans_lt (half_lt_self l)
  have d₂ := g (Icc_subset_Icc_right ls.le ht) d₁
  have v := m.sub (bound_of_dist (EventuallyEq.refl _ _) y.initial d₂.le)
  rw [sub_sub_sub_comm] at v
  exact ⟨f,v.mono (by linarith only [(le_div_iff₀ q).mp (ht.2.trans j)]),b⟩

end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
