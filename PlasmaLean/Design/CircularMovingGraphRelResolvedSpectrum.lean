/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngular

/-! # Limit of the six-species launch for positive limiting temperature -/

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

variable {l P γ : ℕ → ℝ} {S : ℕ → Space →ₗ[ℝ] Space} {J : ℕ → Space}
    {b p q : ℝ}


theorem spectrum_limit (m : Mixture) (pb : 0 < b)
    (hl : Tendsto l atTop (𝓝 b)) (hp : Tendsto P atTop (𝓝 p))
    (small : ∀ n, ∀ x : Space, |⟪S n x,x⟫| ≤ γ n * ‖x‖^2)
    (z : Tendsto γ atTop (𝓝 0)) {d : ℕ → Space} (hd : Tendsto d atTop (𝓝 0))
    {μ : Measure Space} (F : Packet μ) (w : ℝ) (y : Space) :
    Tendsto (fun n =>
      Layer.density F w (l n) (m.number (l n) (P n) (S n)) (d n)
        ((m.moments (l n)).adjust weights (l n)) (axes (S n)) y) atTop
      (𝓝 (Layer.density F w b (m.number b p 0) 0
        ((m.moments b).adjust weights b) (axes 0) y)) := by
  have v := (hl.inv₀ pb.ne').smul (tendsto_const_nhds (x:=y))
  have a := angular_limit m pb hl hp small z hd v
  have c := (tendsto_const_nhds (x:=w)).div (hl.pow 3) (pow_ne_zero _ pb.ne')
  have j := (c.mul ((F.c.tendsto _).comp v)).mul a
  have e (u : Space) :
      shape (m.number b p 0) 0 ((m.moments b).adjust weights b) (axes 0) u =
        m.number b p 0 := by
    simp [shape,Moments.adjusted,deviator,thirdTrace]
  simpa only [Layer.density,e,Function.comp_def,Pi.div_apply] using j

theorem profile_limit (m : Mixture) (pb : 0 < b) (pq : 0 < q)
    (hl : Tendsto l atTop (𝓝 b)) (hp : Tendsto P atTop (𝓝 p))
    (small : ∀ n, ∀ x : Space, |⟪S n x,x⟫| ≤ γ n * ‖x‖^2)
    (z : Tendsto γ atTop (𝓝 0)) (hj : Tendsto J atTop (𝓝 0))
    (y : Species.Momentum) :
    Tendsto (fun n => (m.profile q (l n) (P n) (J n) (S n)).val y) atTop
      (𝓝 ((m.profile q b p 0 0).val y)) := by
  obtain ⟨hd,he⟩ := dipole_limit m pb pq hl hj
  rcases y with ⟨i,x⟩
  have d := spectrum_limit m pb hl hp small z hd m.D.packet (1/2) x
  have t := spectrum_limit m pb hl hp small z
    (tendsto_const_nhds (x:=(0:Space))) m.T.packet (1/2) x
  have e := spectrum_limit m pb hl hp small z he m.E.packet 1 x
  fin_cases i <;> simp only [Densities.val,Mixture.profile,Mixture.modulate,
    Moments.deuteron,Moments.electron,smul_zero] <;>
    first | exact d | exact t | exact e | exact tendsto_const_nhds

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
