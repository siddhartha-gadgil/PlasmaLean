/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphExitChartFlux
public import PlasmaLean.Design.CircularMovingGraphEntropyFlux

/-! # A transported free energy density for a grounded Lorentz flight -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set MeasureTheory Fields
open scoped RealInnerProductSpace

abbrev phaseVolume : Measure PhasePoint := (volume : Measure Space).prod volume

/-- Maxwellian with prescribed value b at zero velocity. -/
def thermalRef (T b m : ℝ) (v : Space) := b * Real.exp (-(kinetic m v)/T)

/-- Entropy in energy units after subtraction of the reference volume term.
It vanishes at zero density, including on the empty part of the wall chart. -/
def thermal (T b m f : ℝ) (v : Space) :=
  T * (entropy f (thermalRef T b m v) - thermalRef T b m v)

@[simp] theorem thermal_zero (T b m : ℝ) (v : Space) : thermal T b m 0 v = 0 := by
  simp [thermal,entropy]

theorem thermal_eq {T b : ℝ} (pt : 0 < T) (pb : 0 < b) (m : ℝ) {f : ℝ}
    (pf : 0 ≤ f) (v : Space) :
    thermal T b m f v = T * (f * Real.log (f/b) - f) + f * kinetic m v := by
  rcases pf.eq_or_lt with e|p
  · simp [← e]
  unfold thermal entropy thermalRef
  rw [Real.log_div p.ne' (mul_pos pb (Real.exp_pos _)).ne',
    Real.log_mul pb.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_div p.ne' pb.ne']
  field_simp
  ring

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Space → Space} {ψ : Space → V} {m q T b h : ℝ}

/-- Free energy including the potential for one specified trial voltage. -/
def charged (ψ : Space → V) (z : V) (T b m q f : ℝ) (x : PhasePoint) :=
  thermal T b m f x.2 + f * ⟪z, q • ψ x.1⟫

omit [FiniteDimensional ℝ V] in
@[simp] theorem charged_zero (ψ : Space → V) (z : V) (T b m q : ℝ)
    (x : PhasePoint) : charged ψ z T b m q 0 x = 0 := by
  simp [charged]

variable (F : ModalFlow B ψ m q) (z : V)

theorem ModalFlow.charged_const (s : Differentiable ℝ ψ) (pt : 0 < T) (pb : 0 < b)
    {f : ℝ} (pf : 0 ≤ f) (x : PhasePoint) (ph : 0 ≤ h) :
    charged ψ z T b m q f (F.run z h x) = charged ψ z T b m q f x := by
  have d := (F.path z x h).energy s h (right_mem_Icc.mpr ph)
  simp only [F.start,inner_sub_right] at d
  unfold charged
  rw [thermal_eq pt pb m pf,thermal_eq pt pb m pf]
  linarith only [congrArg (f * ·) d]

variable {U : Set Space} {K : ℝ × ℝ → Space} {A : Set (ℝ × ℝ)}

/-- Grounding removes the potential term for every lost particle,
also for contacts at the endpoint. -/
theorem ModalFlow.charged_exit (w : ExitChart U K A) (s : Differentiable ℝ ψ)
    (van : ∀ y ∈ frontier U, ψ y = 0) (pt : 0 < T) (pb : 0 < b)
    {f : ℝ} (pf : 0 ≤ f) {p : PhasePoint} (hp : p ∈ F.exitPiece z U K A h) :
    charged ψ z T b m q f (F.fromWall z K p) = thermal T b m f p.2 := by
  rw [← F.charged_const z s pt pb pf _ hp.2.1.1.le]
  have hit : F.run z (p.1 2) (F.fromWall z K p) = (K (p.1 0,p.1 1),p.2) := by
    simpa [ModalFlow.fromWall] using F.inverse z (-(p.1 2)) (K (p.1 0,p.1 1),p.2)
  simp [hit,charged,van _ (w.bij.mapsTo hp.1)]
end PlasmaLean.Circular.Construction.Flow.Persist.Bath
