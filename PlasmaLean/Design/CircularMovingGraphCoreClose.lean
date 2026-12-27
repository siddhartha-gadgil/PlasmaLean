/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCoreKernel
public import PlasmaLean.Design.CircularMovingGraphVacuumInterior
public import PlasmaLean.Design.CircularMovingGraphCompactMotion

/-! # Uniform control of the core field by the displaced trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct

open CoilControl.Newtonian

private theorem component_small {ε : ℝ} (pe : 0 < ε) {b : Space}
    (small : ∀ j : Fin 3, |⟪b,coordVec j⟫| < ε/3) : ‖b‖ < ε := by
  have h (j : Fin 3) : b j ^ 2 < (ε/3)^2 := by
    have w := small j
    rw [coordVec,EuclideanSpace.inner_single_right] at w
    exact sq_lt_sq.mpr (by simpa [abs_of_pos (show 0 < ε/3 by positivity)] using w)
  apply lt_of_pow_lt_pow_left₀ 2 pe.le
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  nlinarith [h 0,h 1,h 2]

variable {i o : CurvedFace} {l μ p q : ℝ} {U V D : Set Space}

def CoreClose (i : CurvedFace) (l : ℝ) (T : Set Space) (ε : ℝ) : Set TraceTuple :=
  {x | ∀ {K : Set Space} {n : ℕ} {j : CoilControl.Jet K n}
    {b d e : Plane → Space} (v : TraceVacuum l j (evaluated x.2.1) b d e)
    {Ψ : Space ≃ₜ Space}, RegularMove Ψ →
    (∀ z, Ψ (i.toTestFace.map z) = Forms.torusMap v.R v.z z) →
    Ψ '' core i.R i.z = core v.R v.z →
    Forms.torusMap v.R v.z = i.chart (synthesis 19 x.1.1) →
    ∀ y ∈ T, y ∈ core v.R v.z → ‖v.F y - (l • i.X) y‖ < ε}

theorem ReferenceStack.near_core (r : ReferenceStack i o l μ p q U V D)
    {T : Set Space} (cp : IsCompact T) (sub : T ⊆ core i.R i.z)
    {ε : ℝ} (pe : 0 < ε) : NearTraces i o (CoreClose i l T ε) := by
  intro A B C E ha _ _ _
  obtain ⟨σ,sg,ori⟩ := i.flux_orientation
  have t : Tendsto (fun x : TraceTuple => (x.1.1,x.2.1))
      (𝓝 (0,A,B,C,E)) (𝓝 (0,A)) := (continuous_fst.fst.prodMk continuous_snd.fst).tendsto _
  have pm := mass_pos
  have h := eventually_all.mpr fun j : Fin 3 =>
    t.eventually (coreKernel_uniform i r.pi l A cp sub (coordVec j)
      (mul_pos pm (show 0 < ε/3 by positivity)))
  filter_upwards [h] with x hx
  intro K n j b d e v Ψ reg chart im eq y hy m
  apply component_small pe
  intro k
  have small := hx k y hy
  rw [← eq,← core_representation i r.oi r.dom.ci ori reg v chart im m,
    ← reference_representation i r.oi r.dom.ci ori r.vi r.dom.first l
      (A := evaluated A) ha (sub hy),← mul_sub,abs_mul,abs_mul,sg,one_mul,abs_of_pos pm] at small
  rw [inner_sub_left]
  exact (mul_lt_mul_iff_right₀ pm).mp small

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
