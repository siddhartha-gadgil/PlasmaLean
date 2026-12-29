/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterSurfaceTest

/-! # The material divergence identity and the outer surface integral -/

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

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


theorem flux_eq (h : RegularMove Ψ) (e : EqOn X V (range (movedPoint Ψ i))) :
    movedFlux Ψ i X = movedFlux Ψ i V := by
  unfold movedFlux
  apply integral_congr_ae
  filter_upwards with y
  rw [h.flux_eq,h.flux_eq,e (mem_range_self y)]

include u

theorem outer_flux (c : ContDiff ℝ 1 X) (b : EqOn X 0 (closure (core v.R v.z))) :
    (∫ x in core v.S v.w \ core v.R v.z, fieldDiv X x) = -movedFlux Ψ o X := by
  have j : movedFlux Ψ i X = 0 := by
    unfold movedFlux
    apply integral_eq_zero_of_ae
    filter_upwards with y
    rw [u.reg.flux_eq,u.first,b (frontier_subset_closure
      ((Faces.first u).subset (mem_range_self y))),Pi.zero_apply,inner_zero_left,mul_zero,Pi.zero_apply]
  have d := u.reg.gauss i u.ref.oi u.axis u.ref.dom.ci c
  have e := u.reg.gauss o u.ref.oo (u.ref.nest (subset_closure u.axis)) u.ref.dom.co c
  rw [u.inner,j,neg_zero] at d
  rw [u.outer] at e
  rw [setIntegral_sdiff v.dom.oi.measurableSet (Rest.div_int v.dom.co c)
    (subset_closure.trans v.nested),d,sub_zero,e]

variable (a : MotionOn v W m I) (ht : t ∈ I)
    (c : ContDiff ℝ 1 X) (k : ContDiff ℝ 1 V)
    (e : EqOn V (surfaceVector v.G m.shell μ q γ t X) (closure (core v.S v.w \ core v.R v.z)))
include a ht c k

theorem residual_int (σ : ℝ) :
    IntegrableOn (fun x => piolaWork v.G m.shell μ q σ γ t X x - fieldDiv V x)
      (core v.S v.w \ core v.R v.z) := by
  have s := middle_side u
  exact (piola_integrable a.shell (a.shellPos _ ht) s.cp s.md (side_mem s) μ q σ γ
    (fun _ _ => c.contDiffAt)).sub (Rest.div_int s.cp k)

include e in
theorem cutoff_work (σ : ℝ) (l : ContDiff ℝ 1 φ) (l₀ : EqOn φ 0 (closure (core v.R v.z)))
    (l₁ : EqOn φ 1 (range (Forms.torusMap v.S v.w))) :
    (∫ x in core v.S v.w \ core v.R v.z, piolaWork v.G m.shell μ q σ γ t (φ • X) x) =
    -movedFlux Ψ o V +
    (∫ x in core v.S v.w \ core v.R v.z, φ x *
      (piolaWork v.G m.shell μ q σ γ t X x - fieldDiv V x)) := by
  have s := middle_side u
  have b : EqOn (φ • V) 0 (closure (core v.R v.z)) := by
    intro x hx
    simp only [Pi.smul_apply',l₀ hx,Pi.zero_apply,zero_smul]
  have j : EqOn (φ • V) V (range (movedPoint Ψ o)) := by
    rw [u.last]
    intro x hx
    simp only [Pi.smul_apply',l₁ hx,Pi.one_apply,one_smul]
  have i := residual_int (γ:=γ) u a ht c k σ
  have g := i.continuousOn_mul_of_subset l.continuous.continuousOn s.cp s.md subset_closure
  rw [← flux_eq u.reg j,← outer_flux u (l.smul k) b,
    ← integral_add (Rest.div_int s.cp (l.smul k)) g]
  exact setIntegral_congr_fun s.md (fun _ hx => product l c k (e (subset_closure hx)) σ)

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
