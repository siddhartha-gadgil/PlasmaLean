/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationMoving
public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationRings

/-! # Two signed C¹ normal graphs with a uniform quadratic height error -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {V : Space → Space} {Φ : Space ≃ₜ Space} {h γ : ℝ}


open Geometry Geometry.Travel

/-- Images of the three open regions in the deformed device. -/
def Regions (v : TraceVacuum l j A M G F) (d : Custom.Bands Ψ i o W)
    (Φ : Space ≃ₜ Space) (f g : Label) : Prop :=
  Φ '' core v.R v.z = body (core v.R v.z) d.first f ∧
  Φ '' ring₁ v = body (core v.S v.w) d.second g \ closure (body (core v.R v.z) d.first f) ∧
  Φ '' ring₂ v W = W \ closure (body (core v.S v.w) d.second g)

theorem regions {d : Custom.Bands Ψ i o W} {f g : Label}
    (w : Φ '' W = W)
    (a : Φ '' core v.R v.z = body (core v.R v.z) d.first f)
    (e : Φ '' core v.S v.w = body (core v.S v.w) d.second g) :
    Regions v d Φ f g := by
  refine ⟨a,?_,?_⟩
  · rw [ring₁,image_sdiff Φ.injective,Φ.image_closure,a,e]
  rw [ring₂,image_sdiff Φ.injective,Φ.image_closure,w,e]

include u

/-- The chart is C¹ in both directions. The displacement parameter may
have either sign, and the tangential velocity is unrestricted. -/
theorem graphheight (d : Custom.Bands Ψ i o W) (c : ContDiff ℝ 1 V)
    (k : tsupport V ⊆ W) :
    ∃ s₀ > (0:ℝ), ∃ C' > (0:ℝ), ∀ s : ℝ, |s| ≤ s₀ →
      ∃ (Φ : Space ≃ₜ Space) (f g : Label), MapAt V s Φ ∧ Φ '' W = W ∧
      Moved (core v.R v.z) d.first V Φ s C' f ∧
      Moved (core v.S v.w) d.second V Φ s C' g ∧ Regions v d Φ f g := by
  obtain ⟨L,h⟩ := speed c (show HasCompactSupport V from u.wall.cp.of_isClosed_subset
    (isClosed_tsupport _) (k.trans subset_closure))
  obtain ⟨X,x,p⟩ := Travel.move d.first (inner_solid u) v.dom.inner u.first h
  obtain ⟨Y,y,q⟩ := Travel.move d.second (outer_solid u) v.dom.outer u.last h
  obtain ⟨a,pa,r⟩ := Metric.mem_nhds_iff.mp ((p.and q).and (small_step L))
  refine ⟨a/2,half_pos pa,max X Y,x.trans_le (le_max_left _ _),?_⟩
  intro s hs
  obtain ⟨⟨m,n⟩,t⟩ := r (show s ∈ ball (0:ℝ) a by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs]
    exact hs.trans_lt (half_lt_self pa))
  obtain ⟨Φ,j⟩ := h.diffeomorphism t
  obtain ⟨f,l⟩ := m j
  obtain ⟨g,o⟩ := n j
  exact ⟨Φ,f,g,j,j.keep k,l.weaken (le_max_left _ _),o.weaken (le_max_right _ _),
    regions (j.keep k) l.interior o.interior⟩

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
