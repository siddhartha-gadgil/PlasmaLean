/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSweepAlgebra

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


def dot3 (u v : Vector3) := u 0*v 0 + u 1*v 1 + u 2*v 2

def movingAxis (K : Angles → Vector3) (v : Angles) (z : Angles) := fderiv ℂ K z v

def gram (K : Angles → Vector3) (z : Angles) :=
  let a := movingAxis K (1,0) z
  let b := movingAxis K (0,1) z
  dot3 a a * dot3 b b - dot3 a b * dot3 a b

def complexInduced (K B : Angles → Vector3) : ComplexMetric :=
  let a := movingAxis K (1,0)
  let b := movingAxis K (0,1)
  ⟨fun z => dot3 (b z) (b z)*(gram K z)⁻¹,
   fun z => -dot3 (a z) (b z)*(gram K z)⁻¹,
   fun z => dot3 (a z) (a z)*(gram K z)⁻¹,
   fun z => dot3 (B z) (B z)⟩

def MetricLip (W : Set ℝ) (U : Set Angles) (g : ℝ → ComplexMetric) :=
  SweepLip W U (fun y => (g y).a) ∧ SweepLip W U (fun y => (g y).b) ∧
  SweepLip W U (fun y => (g y).c) ∧ SweepLip W U (fun y => (g y).e)

variable {W : Set ℝ} {U S : Set Angles} {K G : ℝ → Angles → Vector3}

theorem SweepLip.dot (a : SweepLip W U K) (b : SweepLip W U G) :
    SweepLip W U (fun y z => dot3 (K y z) (G y z)) :=
  (((a.component 0).mul (b.component 0)).add ((a.component 1).mul (b.component 1))).add
    ((a.component 2).mul (b.component 2))

theorem SweepLip.metric (a : SweepLip W U K) (b : SweepLip W U G)
    (hol : ∀ y ∈ W, AnalyticOnNhd ℂ (K y) U)
    {r c : ℝ} (pr : 0 < r) (sub : ∀ z ∈ S, ball z r ⊆ U)
    (pc : 0 < c) (low : ∀ y ∈ W, ∀ z ∈ S, c ≤ ‖gram (K y) z‖) :
    MetricLip W S (fun y => complexInduced (K y) (G y)) := by
  have u := a.axis hol pr sub (1,0)
  have v := a.axis hol pr sub (0,1)
  have l := u.dot u
  have m := u.dot v
  have n := v.dot v
  have j : SweepLip W S (fun y z => gram (K y) z) := (l.mul n).add (m.mul m).neg
  have g := j.inv pc low
  have e := b.mono (show S ⊆ U from fun z hz => sub z hz (mem_ball_self pr))
  exact ⟨n.mul g,m.neg.mul g,l.mul g,e.dot e⟩

theorem dot3_lift (u v : Space) : dot3 (liftVector u) (liftVector v) = (inner ℝ u v : ℂ) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three,
    dot3,liftVector,mul_comm]

def AgreesMetric (g : ComplexMetric) (m : MetricData) (p : Plane) :=
  g.a (embedPoint p) = (m.a p : ℂ) ∧ g.b (embedPoint p) = (m.b p : ℂ) ∧
  g.c (embedPoint p) = (m.c p : ℂ) ∧ g.e (embedPoint p) = (m.e p : ℂ)

theorem complexInduced_real {K G : Angles → Vector3} {k g : Map3} {p : Plane}
    (hol : DifferentiableAt ℂ K (embedPoint p)) (dk : DifferentiableAt ℝ k p)
    (eq : ∀ᶠ q in 𝓝 p, K (embedPoint q) = liftVector (k q))
    (b : G (embedPoint p) = liftVector (g p)) :
    AgreesMetric (complexInduced K G) (induced k g) p := by
  let L : Space →L[ℝ] Vector3 := ContinuousLinearMap.pi fun j =>
    Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j)
  have left := (hol.hasFDerivAt.restrictScalars ℝ).comp p Cauchy.base.hasFDerivAt
  have right := L.hasFDerivAt.comp p dk.hasFDerivAt
  have eql : K ∘ Cauchy.base =ᶠ[𝓝 p] L ∘ k := eq
  have der (w : Plane) : movingAxis K (embedPoint w) (embedPoint p) =
      liftVector (fderiv ℝ k p w) :=
    DFunLike.congr_fun (left.unique (right.congr_of_eventuallyEq eql)) w
  have u : movingAxis K (1,0) (embedPoint p) = liftVector (fderiv ℝ k p (1,0)) := by
    simpa [embedPoint] using der (1,0)
  have v : movingAxis K (0,1) (embedPoint p) = liftVector (fderiv ℝ k p (0,1)) := by
    simpa [embedPoint] using der (0,1)
  simp only [AgreesMetric,complexInduced,induced,gram,b,u,v,dot3_lift,pow_two,div_eq_mul_inv,
    Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_inv,Complex.ofReal_sub,and_self]

end Persist
end PlasmaLean.Circular.Construction.Flow
