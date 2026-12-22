/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSweepMetric

/-! # Complex sweeps of a phase-normalized strip family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c τ β x : ℝ}
  {f : ℝ → ℝ} {r : ℝ} {H : ℝ ≃o ℝ} {d : SectionWitness F R z ι}

open CoilControl

open RotationSeries

open PlasmaLean.Circular.Construction.Flow.Cauchy


variable {W : Set ℝ} {U S : Set Angles} {Y : ℝ → ℂ → Angles}
  {γ b D δ : ℝ}

def travelLift (d : SectionWitness F R z ι) (B : Space → Space) (O : Set (ℂ × Angles))
    (G : ℂ × Angles → Vector3) :=
  ∀ (s : ℝ) (q : Plane), ((s:ℂ),embedPoint q) ∈ O →
    G (s,embedPoint q) = liftVector (travelChart d B (s,q))

theorem sweepLift_real {G : ℂ × Angles → Vector3} {O : Set (ℂ × Angles)}
    {y : ℝ} {q : Plane}
    (ch : travelLift d B O G)
    (re : ∀ t : ℝ, RealPair (Y (offset d y) t))
    (ins : ((q.2:ℂ),sweepArg d Y y (embedPoint q)) ∈ O) :
    sweepLift d Y G y (embedPoint q) = liftVector
      (timeChart (travelChart d B) d.k (offset d y) (traceReal (Y (offset d y))) q) := by
  have lin : labelLin d.k (offset d y) q = y*q.2-q.1 := by
    simp [labelLin,offset,mul_div_cancel_left₀ _ two_pi_pos.ne']
  let t := y*q.2-q.1
  have e : sweepArg d Y y (embedPoint q) = embedPoint (traceReal (Y (offset d y)) t) := by
    have a := re t
    unfold sweepArg
    rw [show (y:ℂ)*(embedPoint q).2-(embedPoint q).1 = (t:ℂ) by simp [t,embedPoint] ]
    apply Prod.ext <;> apply Complex.ext <;> simp [embedPoint,traceReal,a.1,a.2]
  rw [e] at ins
  rw [sweepLift,e,timeChart,lin]
  exact ch _ _ ins

def sweepMetric (d : SectionWitness F R z ι) (Y : ℝ → ℂ → Angles)
    (G L : ℂ × Angles → Vector3) (y : ℝ) :=
  complexInduced (sweepLift d Y G y) (sweepLift d Y L y)

theorem sweepMetric_real {G L : ℂ × Angles → Vector3} {O : Set (ℂ × Angles)}
    {y : ℝ} {q : Plane}
    (ch : travelLift d B O G)
    (field : ∀ (s : ℝ) (p : Plane), ((s:ℂ),embedPoint p) ∈ O →
      L (s,embedPoint p) = liftVector (B (travelChart d B (s,p))))
    (hq : q ∈ box)
    (re : ∀ t : ℝ, RealPair (Y (offset d y) t))
    (ins : ∀ᶠ a : Plane in 𝓝 q, ((a.2:ℂ),sweepArg d Y y (embedPoint a)) ∈ O)
    (sw : Sweep (track B) (d.chart.C ∘ traceReal (Y (offset d y))) (offset d y/(2*π)) B)
    (hol : DifferentiableAt ℂ (sweepLift d Y G y) (embedPoint q))
    (dk : DifferentiableAt ℝ (stripSurface d B Y y) q) :
    AgreesMetric (sweepMetric d Y G L y)
      (induced (stripSurface d B Y y) (B ∘ stripSurface d B Y y)) q := by
  have eq : ∀ᶠ a : Plane in 𝓝 q, sweepLift d Y G y (embedPoint a) =
      liftVector (stripSurface d B Y y a) := by
    filter_upwards [ins,swept_chart d sw hq] with a ha he
    exact (sweepLift_real ch re ha).trans (congrArg liftVector he.symm)
  apply complexInduced_real hol dk eq
  let v := sweepArg d Y y (embedPoint q)
  let p : Plane := (v.1.re,v.2.re)
  have e : v = embedPoint p := by
    have h : RealPair v := by
      unfold v sweepArg
      rw [show (y:ℂ)*(embedPoint q).2-(embedPoint q).1 = ((y*q.2-q.1:ℝ):ℂ) by simp [embedPoint] ]
      exact re _
    apply Prod.ext <;> apply Complex.ext <;> simp [p,embedPoint,h.1,h.2]
  have m : ((q.2:ℂ),v) ∈ O := ins.self_of_nhds
  rw [e] at m
  have g : G (q.2,v) = liftVector (stripSurface d B Y y q) := eq.self_of_nhds
  rw [e,ch _ _ m] at g
  have a := congrArg project g
  rw [project_lift,project_lift] at a
  change L (q.2,v) = liftVector (B (stripSurface d B Y y q))
  rw [e,field _ _ m,a]

end Persist
end PlasmaLean.Circular.Construction.Flow
