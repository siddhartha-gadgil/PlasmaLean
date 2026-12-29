/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditVacuum

/-! # Green residuals on the physical pieces of a finite energy motion -/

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

namespace Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

def sheet (J : Label) (f : Surface) (h : Label) : ℝ :=
  ∫ z, f z * (J z * h z) ∂cellMeasure

theorem sheet_pair {J h : Label} (f : Surface) (c : Continuous J) (r : Continuous h) :
    sheet J f h = ⟪f,surface (c.mul r)⟫ := by
  rw [sheet,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(surface_mem (c.mul r)).coeFn_toLp] with z e
  rw [surface,e,Real.inner_apply,Pi.mul_apply,mul_comm]

def magnetic (D : Set Space) (B : Space → Space) (Q : ShellL2 D)
    (μ : ℝ) (V : Space → Space) : ℝ :=
  μ⁻¹ * ∫ y in D, ⟪Q y,frozen V B y⟫

/-- Work minus the represented volume force. The last term uses the positive
operator convention, with w equal to minus the averaged acceleration. -/
def plasma (D : Set Space) (B : Space → Space) (Q : ShellL2 D)
    (d : L2box D ℝ) (w : ShellL2 D) (μ γ p ρ : ℝ) (V : Space → Space) : ℝ :=
  magnetic D B Q μ V + γ*p*(∫ y in D, ⟪d y,fieldDiv V y⟫) -
    ρ*(∫ y in D, ⟪w y,V y⟫)

structure Charges where
  inner : (Space → Space) → ℝ
  middle : (Space → Space) → ℝ
  gap : (Space → Space) → ℝ
  first : Label → ℝ
  last : Label → ℝ

def Balanced (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (W : Set Space) (r : Charges) : Prop :=
  ∀ {f g I J Z}, WallMotion i o Ψ W f g I J Z →
    r.inner I + r.middle J + r.gap Z + r.first f + r.last g = 0

variable (e : Strain u s) (k : Labels u s)

def residual (x : s.V) (w : Dilation.KineticSpace v) : Charges where
  inner := plasma (Core v) v.F (e.B₁ x) (e.d₁ x) (coreField v ρ w) μ γ p ρ
  middle := plasma (Middle v) v.G (e.B₂ x) (e.d₂ x) (shellField v σ w) μ γ q σ
  gap := magnetic (Exterior v W) (H+v.correction.Y) (e.B₃ x) μ
  first h := μ⁻¹ * sheet (normalJump (torusMap v.R v.z) (movedNormal Ψ i) v.F v.G) (k.f x) h
  last h := μ⁻¹ * sheet
    (normalJump (torusMap v.S v.w) (movedNormal Ψ o) v.G (H+v.correction.Y)) (k.g x) h

set_option maxHeartbeats 700000 in
theorem total (hr : 0 < ρ) (hs : 0 < σ) (x : s.V) (w : Dilation.KineticSpace v)
    (a : Motion i o Ψ) {Z : Space → Space}
    (d : WallMotion i o Ψ W (first a) (last a) (X a) (Y a) Z) :
    let r := residual u s e k x w
    r.inner (X a) + r.middle (Y a) + r.gap Z + r.first (first a) + r.last (last a) =
      form s.j x (s.i a) - ⟪w,s.j (s.i a)⟫ := by
  dsimp only [residual,plasma,magnetic]
  rw [paired u s e k,s.lift,pair_mass hr hs,vacuum_pair u s e x a d,
    sheet_pair _ (jump_reg u).1 (d.labels u.reg).1.continuous,
    sheet_pair _ (jump_reg u).2 (d.labels u.reg).2.2.1.continuous]
  erw [tested (frozen_local_mem v.dom.ci v.coreVac.isOpen v.dom.first d.cx v.coreVac.contDiffOn),
    tested (frozen_local_mem (cp_middle v) v.shellVac.isOpen
      ((inc_middle v).trans v.dom.middle) d.cy v.shellVac.contDiffOn),
    tested (mem v.dom.ci (continuous_fieldDiv d.cx)),
    tested (mem (cp_middle v) (continuous_fieldDiv d.cy)),
    tested (mem v.dom.ci d.cx.continuous),tested (mem (cp_middle v) d.cy.continuous)]
  ring!

theorem balance_iff (hr : 0 < ρ) (hs : 0 < σ) (x : s.V) (w : Dilation.KineticSpace v) :
    Balanced i o Ψ W (residual u s e k x w) ↔ Represents s.j x w := by
  constructor
  · intro h y
    induction y using s.dense.induction_on with
    | hp => exact isClosed_eq (by unfold form; fun_prop) (by fun_prop)
    | ih a =>
      obtain ⟨Z,d⟩ := (valid a).launch u.ref.oo u.wall.op (by rw [u.outer]; exact u.gap)
      exact sub_eq_zero.mp ((total u s e k hr hs x w a d).symm.trans (h d))
  intro h f g I J Z d
  let a : Motion i o Ψ := ⟨(f,g,I,J),show PlasmaMotion i o Ψ f g I J from
    ⟨d.cx,d.cy,d.first,d.inner,d.outer⟩⟩
  exact (total u s e k hr hs x w a d).trans (sub_eq_zero.mpr (h _))

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
