/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionRestMotion
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionEstimate

/-! # The launch equilibrium solves the evolution equations for all times -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}


namespace Rest

include u

/-- Each of the three test velocities may be chosen independently, up
to the two normal trace conditions and the Dirichlet wall condition. -/
theorem momentum (ρ σ γ t : ℝ) :
    Momentum v W μ p q ρ σ γ rest t (H+v.correction.Y) := by
  intro X Z L w
  obtain ⟨a,b,c,m,n,z⟩ := w
  simp only [rest,Homeomorph.refl_apply,image_id] at a b c
  obtain ⟨i,o⟩ := jumps u m n
  rw [show rest.shell = rest.inner from rfl,work,work]
  simp only [rest,Homeomorph.refl_apply,image_id]
  rw [core_work u a,shell_work u b,gap_work u c z,i,o]
  ring

/-- The time-independent launch satisfies the equations for every
choice of reference mass densities and adiabatic exponent. The
physical regime of positive densities and γ > 1 is included. -/
theorem equations (ρ σ γ t : ℝ) : Equations v H W μ p q ρ σ γ rest t :=
  ⟨H+v.correction.Y,vacuum u,momentum u ρ σ γ t⟩

omit u in
theorem launch : Launch rest := ⟨rfl,rfl,rfl⟩

/-- The same reference device supplies a solution on any prescribed interval. -/
theorem solution (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ) (I : Set ℝ) :
    Solution v H W μ p q ρ σ γ rest I :=
  ⟨motion v W I,launch,pr,ps,pg,fun t _ => equations u ρ σ γ t⟩

omit u in
theorem motion_energy (v : TraceVacuum l j A M G F) (μ ρ σ t : ℝ) :
    motionEnergy v μ ρ σ rest t = 0 := by
  simp [motionEnergy,kinetic,rest,Material.velocity]

theorem energy (ρ σ γ t : ℝ) :
    totalEnergy v H W μ p q ρ σ γ rest t = base v H W μ p q γ := by
  have k := motion_energy v μ ρ σ t
  unfold totalEnergy base potential
  rw [show rest.gap t = Homeomorph.refl _ from rfl,vacuum_energy u,
    show rest.inner t = Homeomorph.refl _ from rfl,
    show rest.shell t = Homeomorph.refl _ from rfl,Homeomorph.refl_apply,image_id]
  unfold motionEnergy at k
  linarith only [k]

omit u in
theorem graph (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (W : Set Space) (t : ℝ) :
    Graphs i o Ψ W 0 0 (rest.gap t) := by
  refine ⟨⟨0,chart W,contDiff_const,?_,by simp⟩,?_,?_⟩
  · intro x
    norm_num
  · intro a
    simp [rest]
  intro a
  simp [rest]

end Rest

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
