/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCorrectionError

/-! # Estimating the full corrected defect by the graph intersection property -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

def GraphTrace (P : Angles → Angles) (Y : ℂ → Angles) (Ω L : ℝ) : Prop :=
  ∃ (Q : Plane → Plane) (H : ℝ ≃ₜ ℝ) (I : ℝ → ℝ),
    MeetsGraphs 1 5 Q ∧ Continuous I ∧ (∀ t, H (t+2*π) = H t+2*π) ∧
    Function.Periodic I (2*π) ∧ (∀ t, I t ∈ Icc 1 5) ∧
    (∀ x y, |I x - I y| ≤ L * |H x - H y|) ∧
    ∀ t : ℝ, residual P Y Ω t = embedPoint (Q (H t,I t)) - embedPoint (H (t+Ω),I (t+Ω))

structure Vertical (A : ℂ → Angles →L[ℂ] Angles) (w K : ℝ) : Prop where
  real : ∀ t : ℝ, (A t (0,1)).1 = 0
  ratio : ∀ t : ℝ, ∀ z : ℂ, |z.im| < w → ‖A z (0,1)‖ ≤ K * ‖A t (0,1)‖

theorem FrameStep.estimate {P : Angles → Angles} {X : ℂ → Angles}
    {A D : ℂ → Angles →L[ℂ] Angles} {f g T ξ η : ℂ → ℂ} {Ω w C U V J K L : ℝ}
    (h : FrameStep P X A D f g T Ω w C) (v : Vertical A w K)
    (pw : 0 < w) (pk : 0 ≤ K) (pl : 0 ≤ L)
    (graph : GraphTrace P (update X A ξ η) Ω L)
    (bx : ∀ z : ℂ, |z.im| < w → ‖ξ z‖ ≤ U)
    (by' : ∀ z : ℂ, |z.im| < w → ‖η z‖ ≤ V)
    (dx : ∀ z : ℂ, |z.im| < w → ξ (z+Ω) - ξ z = f z + T z*η z)
    (dy : ∀ z : ℂ, |z.im| < w → η (z+Ω) - η z = g z - avg g)
    (tay : ∀ z : ℂ, |z.im| < w →
      ‖P (update X A ξ η z) - (P (X z) + D z (A z (ξ z,η z)))‖ ≤ J) :
    ∀ z : ℂ, |z.im| < w →
      ‖residual P (update X A ξ η) Ω z‖ ≤ (1 + K*(1+L))*((U+V)*C + J) := by
  obtain ⟨Q,H,I,hit,ci,deg,per,hi,lip,real⟩ := graph
  apply absorb_mean hit H I ci deg per hi pw pl pk lip _ (fun z => A (z+Ω) (0,1))
    (avg g) real
  · intro t
    simpa using v.real (t+Ω)
  · intro t z hz
    simpa using v.ratio (t+Ω) (z+Ω) (by simpa using hz)
  · intro z hz
    exact h.remainder hz (bx z hz) (by' z hz) (dx z hz) (dy z hz) (tay z hz)

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
