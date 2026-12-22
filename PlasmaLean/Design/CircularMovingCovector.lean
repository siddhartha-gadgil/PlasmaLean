/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingUniformReturn

/-! # The angular components of the field one-form on the complex sweep -/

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

def covector (K G : Angles → Vector3) (v : Angles) (z : Angles) :=
  dot3 (G z) (movingAxis K v z)

theorem SweepLip.covector {K G : ℝ → Angles → Vector3}
    (a : SweepLip W U K) (b : SweepLip W U G)
    (hol : ∀ y ∈ W, AnalyticOnNhd ℂ (K y) U)
    {u : ℝ} (pr : 0 < u) (sub : ∀ z ∈ S, ball z u ⊆ U) (v : Angles) :
    SweepLip W S (fun y => Persist.covector (K y) (G y) v) :=
  (b.mono (show S ⊆ U from fun z hz => sub z hz (mem_ball_self pr))).dot (a.axis hol pr sub v)

theorem covector_analytic {K G : Angles → Vector3} {z : Angles}
    (a : AnalyticAt ℂ K z) (b : AnalyticAt ℂ G z) (v : Angles) :
    AnalyticAt ℂ (covector K G v) z := by
  have col (v : Angles) : AnalyticAt ℂ (movingAxis K v) z :=
    ((a.fderiv.contDiffAt (n := ⊤)).clm_apply contDiffAt_const).analyticAt
  have dot {A B : Angles → Vector3} (aa : AnalyticAt ℂ A z) (ab : AnalyticAt ℂ B z) :
      AnalyticAt ℂ (fun q => dot3 (A q) (B q)) z := by
    have m (j : Fin 3) : AnalyticAt ℂ (fun q => A q j * B q j) z :=
      (((ContinuousLinearMap.proj j : Vector3 →L[ℂ] ℂ).analyticAt _).comp aa).mul
        (((ContinuousLinearMap.proj j : Vector3 →L[ℂ] ℂ).analyticAt _).comp ab)
    exact ((m 0).add (m 1)).add (m 2)
  exact dot b (col v)

theorem covector_real {K G : Angles → Vector3} {k g : Map3} {p : Plane}
    {ω : ℝ} (seed : MarkedSeed k g ω β)
    (hol : DifferentiableAt ℂ K (embedPoint p))
    (eq : ∀ᶠ q in 𝓝 p, K (embedPoint q) = liftVector (k q))
    (b : G (embedPoint p) = liftVector (g p)) (v : Plane) :
    covector K G (embedPoint v) (embedPoint p) = (fderiv ℝ seed.F p v : ℂ) := by
  have dk := (seed.ak p (mem_univ _)).differentiableAt
  let L : Space →L[ℝ] Vector3 := ContinuousLinearMap.pi fun j =>
    Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j)
  have left := (hol.hasFDerivAt.restrictScalars ℝ).comp p Cauchy.base.hasFDerivAt
  have right := L.hasFDerivAt.comp p dk.hasFDerivAt
  have eql : K ∘ Cauchy.base =ᶠ[𝓝 p] L ∘ k := eq
  have der (w : Plane) : movingAxis K (embedPoint w) (embedPoint p) =
      liftVector (fderiv ℝ k p w) :=
    DFunLike.congr_fun (left.unique (right.congr_of_eventuallyEq eql)) w
  rw [covector,der,b,dot3_lift,seed.pot]

theorem sweepCovector_real {G L : ℂ × Angles → Vector3} {O : Set (ℂ × Angles)}
    {y : ℝ} {q : Plane}
    (ch : travelLift d B O G)
    (field : ∀ (s : ℝ) (p : Plane), ((s:ℂ),embedPoint p) ∈ O →
      L (s,embedPoint p) = liftVector (B (travelChart d B (s,p))))
    (hq : q ∈ box)
    (re : ∀ t : ℝ, RealPair (Y (offset d y) t))
    (ins : ∀ᶠ a : Plane in 𝓝 q, ((a.2:ℂ),sweepArg d Y y (embedPoint a)) ∈ O)
    (sw : Sweep (track B) (d.chart.C ∘ traceReal (Y (offset d y))) (offset d y/(2*π)) B)
    (hol : DifferentiableAt ℂ (sweepLift d Y G y) (embedPoint q))
    (seed : MarkedSeed (stripSurface d B Y y) (B ∘ stripSurface d B Y y) y β)
    (w : Plane) :
    covector (sweepLift d Y G y) (sweepLift d Y L y) (embedPoint w) (embedPoint q) =
      (fderiv ℝ seed.F q w : ℂ) := by
  have eq : ∀ᶠ a : Plane in 𝓝 q, sweepLift d Y G y (embedPoint a) =
      liftVector (stripSurface d B Y y a) := by
    filter_upwards [ins,swept_chart d sw hq] with a ha he
    exact (sweepLift_real ch re ha).trans (congrArg liftVector he.symm)
  refine covector_real seed hol eq ?_ w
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
