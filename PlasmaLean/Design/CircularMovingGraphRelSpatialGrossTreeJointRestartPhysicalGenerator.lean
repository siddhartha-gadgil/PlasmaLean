/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartLaboratory

/-! # The physical generator of a time-dependent phase probe -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


open Gross
set_option synthInstance.maxSize 256


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

variable {g : State → ℝ} {H : Measure Run}

namespace Dilated

variable {z₀ : Book} {μ₀ : Measure Book} {ℓ : ℝ}

variable {ξ : ℝ → ℝ} {φ ψ : Space → ℝ}


def observable (ξ : ℝ → ℝ) (φ ψ : Space → ℝ) (x : State) :=
  ξ x.1 * (φ x.2.1 * ψ x.2.2)

/-- The local generator uses laboratory fields, the unchanged charge and
momentum, and the angular scattering frequency per physical second. -/
def operator (i : Fin 4) (E B : ℝ → Space → Space) (ν : ℝ → ℝ)
    (ξ : ℝ → ℝ) (φ ψ : Space → ℝ) (x : State) :=
  deriv ξ x.1 * (φ x.2.1 * ψ x.2.2) + ξ x.1 *
    (ψ x.2.2 * fderiv ℝ φ x.2.1 (SI.speed i x.2.2) +
      φ x.2.1 * (fderiv ℝ ψ x.2.2
        (SI.force (SI.charge i) i (E x.1 x.2.1) (B x.1 x.2.1) x.2.2) +
        ν ‖x.2.2‖ * Bath.AngleTest.lap ψ x.2.2))

def timeProbe (κ : ℝ) (ξ : ℝ → ℝ) (t : ℝ) := ξ (κ*t)

theorem timeProbe_deriv (h : ContDiff ℝ ∞ ξ) (κ t : ℝ) :
    deriv (timeProbe κ ξ) t = deriv ξ (κ*t) * κ := by
  have a := (h.differentiable (by simp) (κ*t)).hasDerivAt
  have b : HasDerivAt (fun t : ℝ => κ*t) κ t := by simpa using (hasDerivAt_id' t).const_mul κ
  exact (a.comp t b).deriv

theorem spatialProbe_deriv (f : ContDiff ℝ ∞ φ) (κ : ℝ) (x : Space) :
    fderiv ℝ (Dilute.probe κ φ) x = κ • fderiv ℝ φ (κ • x) := by
  have d : fderiv ℝ (Dilute.probe κ φ) x = _ :=
    ((f.differentiable (by simp) (κ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul κ)).fderiv
  rw [d]
  ext v
  simp

theorem field_expand (p : 0 < κ) (E : ℝ → Space → Space) (t : ℝ) (x : Space) :
    Dilute.field κ E (κ*t) (κ • x) = κ⁻¹ • E t x := by
  rw [Dilute.field,mul_div_cancel_left₀ _ p.ne',Dilute.back,inv_smul_smul₀ p.ne']

theorem operator_expand (p : 0 < κ) (y : SI.System W) (i : Fin 4)
    (h : ContDiff ℝ ∞ ξ) (f : ContDiff ℝ ∞ φ) (ψ : Space → ℝ) (x : State) :
    operator i (Dilute.field κ y.E) (Dilute.field κ y.B) (fun r => y.ν i r / κ)
      ξ φ ψ (expand κ x) =
    (tensor y i (timeProbe κ ξ) (Dilute.probe κ φ) ψ).2.1 x / κ := by
  obtain ⟨t,z,v⟩ := x
  have u : (κ • fderiv ℝ φ (κ • z)) (SI.speed i v) =
      κ * fderiv ℝ φ (κ • z) (SI.speed i v) := rfl
  simp only [operator,expand,tensor,field_expand p,Dilute.lorentz,generator_si,
    timeProbe_deriv h,spatialProbe_deriv f,pairRead,timeProbe,Dilute.probe,
    u,smul_eq_mul,map_smul]
  field_simp

end Dilated
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
