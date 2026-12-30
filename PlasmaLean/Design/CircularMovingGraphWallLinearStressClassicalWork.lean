/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressClassicalMotion

/-! # The two classical pressure differences in the tested equation -/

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
namespace WallLinear
open WallClose

namespace Stress
open Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

variable {e : Strain u s} {k : Audit.Labels u s} {x : s.V} {w : Dilation.KineticSpace v}

variable {u s} (a : Spatial u s e k x)

/-- After the bulk equations have been imposed, the whole spatial weak
residual is the sum of the two classical moving pressure jumps. -/
theorem Spatial.work_sum (b : a.bulk w) {f g : Label} {I J T : Space → Space}
    (d : WallMotion i o Ψ W f g I J T) :
    let r := Audit.residual u s e k x w
    r.inner I + r.middle J + r.gap T + r.first f + r.last g =
      boundary Ψ i a.first f + boundary Ψ o a.last g := by
  obtain ⟨h,z⟩ := faces u
  obtain ⟨m,n,p₁⟩ := z
  have d₁ : Audit.component Ψ i I = f := funext d.first
  have d₂ : Audit.component Ψ i J = f := funext d.inner
  have d₃ : Audit.component Ψ o J = g := funext d.outer
  have d₄ : Audit.component Ψ o T = g := funext d.last
  have r₁ := (a.core.on_face u.reg (WallPath.inner_side v) h μ (γ*p)).1
  have r₂ := (a.shell.on_face u.reg (WallPath.middle_side u) m μ (γ*q)).1
  have r₃ := (a.shell.on_face u.reg (WallPath.middle_side u) n μ (γ*q)).1
  have r₄ := trace_cont u.reg (WallPath.outer_side u) p₁ a.gap μ 0
  have j := jump_continuous (u := u)
  have l := (d.labels u.reg).1.continuous
  have r := (d.labels u.reg).2.2.1.continuous
  dsimp only [Audit.residual]
  rw [core_force u a.core b.1 d.cx,shell_force u a.shell b.2 d.cy,
    gap_work u s e a.gap d.cz d.supp,d₁,d₂,d₃,d₄,Spatial.first,Spatial.last,
    boundary_sum u.reg j.1 r₁ r₂ a.f.1 a.read₁ l,
    boundary_sum u.reg j.2 r₃ r₄ a.g.1 a.read₂ r,u.first,u.last]
  ring

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
