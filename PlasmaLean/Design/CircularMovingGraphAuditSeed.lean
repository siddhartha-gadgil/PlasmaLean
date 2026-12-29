/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditPrescribed
public import PlasmaLean.Design.CircularPersistProfile
public import PlasmaLean.Design.CircularPersistSign
public import PlasmaLean.Design.CircularGermSmall

/-! # The reference twist curves and the two rotation conventions -/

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

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace


namespace AxisAudit
variable {P : Poly} (s : InteriorSeed P)

/-- The reference curve in the lifted twist coordinates of the return.
Its angular velocity is bounded away from zero in this parametrization. -/
theorem reference_curve :
    ∃ (X : ℝ → Plane) (α : ℝ), AnalyticOnNhd ℝ X univ ∧
      (∀ t, X (t+2*π) = X t + (2*π,0)) ∧
      (∀ t, deriv (fun x => (X x).1) t ∈ Icc (1/2:ℝ) (3/2)) ∧
      (∀ t, s.d.chart.C (X t) = s.d.Z (t+α)) ∧
      (∀ t, (X t).2 = s.f (X t).1) ∧
      (∀ t, X t ∈ Persist.band s.f s.r) ∧
      (∀ t, s.d.chart.R (X t) = X (t+s.d.Ω)) ∧
      AnalyticOnNhd ℝ s.f univ ∧ Function.Periodic s.f (2*π) ∧
      0 < s.c ∧ |s.σ| = 1 ∧
      ∀ q ∈ Persist.band s.f s.r,
        AnalyticAt ℝ s.d.chart.C q ∧ (fderiv ℝ s.d.chart.C q).det ≠ 0 ∧
        AnalyticAt ℝ s.d.chart.R q ∧
        s.c < s.σ * deriv (fun t => (s.d.chart.R (q.1,t)).1) q.2 := by
  obtain ⟨τ,b,r,E,g,α,ins,rot,phase,an⟩ := phased s.d
  obtain ⟨_,unique⟩ := profile s.d s.rad s.pf s.eq s.ins
  have eq (t) : (g.X t).2 = s.f (g.X t).1 :=
    unique _ (ins t) ⟨_,(phase t).symm⟩
  refine ⟨g.X,α,an,?_,g.slope,phase,eq,?_,rot,s.af,s.pf,s.pc,s.sg,?_⟩
  · intro t
    ext <;> simp [InvariantGraph.X,g.degree,g.periodic t]
  · intro t
    change |(g.X t).2 - s.f (g.X t).1| < s.r
    simpa [eq] using s.rad
  intro q h
  obtain ⟨_,_,_,_,a⟩ := signed_chart s.d
  obtain ⟨c,d,e,_⟩ := a q (s.ins h)
  exact ⟨c,d,e,s.seed q h⟩

/-- Both normalized rotation numbers satisfy the same distance bound.
The return increment itself is in radians and has a chord bound. -/
theorem frequencies :
    s.ι = s.d.k - s.d.Ω/(2*π) ∧ 0 < s.γ ∧
    (∀ j : ℕ, 0 < j → ∀ m : ℤ,
      2*s.γ / (j:ℝ) ≤ |j*s.ι - m| ∧
      2*s.γ / (j:ℝ) ≤ |j*(s.d.Ω/(2*π)) - m|) ∧
    ∃ c > (0:ℝ), ∀ j : ℕ, 0 < j →
      c / j ≤ ‖Complex.exp (((j:ℝ)*s.d.Ω : ℝ) * Complex.I) - 1‖ := by
  have h := retained_relabel s.ret s.d.k
  have eq : (s.d.k:ℝ) - s.ι = s.d.Ω/(2*π) := by linarith only [s.d.label]
  rw [eq] at h
  refine ⟨s.d.label,s.pg,?_,?_⟩
  · intro j hj m
    simpa only [pow_one] using And.intro (s.ret j hj m) (h j hj m)
  obtain ⟨A,B,τ,b,r,L,_,_,ht,hb,_,hf,sh,_⟩ := s.d.polar
  refine ⟨b^2 * (|τ|/(4*π)),by positivity,?_⟩
  intro j hj
  rw [sh,div_le_iff₀ (by exact_mod_cast hj : (0:ℝ) < j),mul_comm _ (j:ℝ)]
  simpa only [CircleEquation.shift] using hf.2 j hj

end AxisAudit

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
