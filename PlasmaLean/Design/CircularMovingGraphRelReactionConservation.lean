/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionTest

/-! # Exact four-momentum, kinetic release and charge on an arbitrary momentum fiber -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species
open scoped ENNReal

open Collision

/-- The exact two-body boost conserves four-momentum at every active
laboratory draw, before any integration against local populations. -/
theorem active_conserves {c : ℝ} {y : Draw} (h : y ∈ active c) :
    alpha y.1 y.2 + neutron y.1 y.2 = y.1.1 + y.1.2 ∧
    Collision.H A (alpha y.1 y.2) + Collision.H N (neutron y.1 y.2) =
      Collision.H D y.1.1 + Collision.H T y.1.2 := by
  obtain ⟨i,a,e⟩ := accepted_incident h
  have f : labFrame (i.pD,i.pT) = i.frame := (centered_frame _).symm.trans i.coordinates
  rw [e]
  unfold alpha neutron
  simp only [f]
  exact i.four_momentum a (mem_sphere_zero_iff_norm.mp y.2.property)

/-- The true kinetic increment is the literal central mass defect. -/
theorem active_release {c : ℝ} {y : Draw} (h : y ∈ active c) :
    increment (fun i => kineticTest (masses i)) y = Q := by
  change kineticTest A (alpha y.1 y.2) + kineticTest N (neutron y.1 y.2) -
    (kineticTest D y.1.1 + kineticTest T y.1.2) = Q
  have e := mass_defect
  unfold Collision.M at e
  unfold kineticTest
  linarith only [e,(active_conserves h).2]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (P : Parameters)
    (hp : p = 1 ∨ p = 2) (θ : Activation p) (t : ℝ) (u : Fiber p)

/-- Zero net change of total relativistic energy, including rest masses. -/
theorem activated_energy :
    (∫ y, activated P hp θ t u y * Collision.H (masses y.1) y.2 ∂Flight.Species.μ) = 0 := by
  have c (i : Fin 6) : Continuous (Collision.H (masses i)) := by
    unfold Collision.H
    fun_prop
  refine (activated_balance P u hp θ t c (k := 0) ?_).trans (zero_mul _)
  intro y h
  exact sub_eq_zero.mpr (active_conserves h).2

/-- Exact kinetic power in keV with its own physical event rate. -/
theorem activated_kinetic :
    (∫ y, activated P hp θ t u y * kineticTest (masses y.1) y.2 ∂Flight.Species.μ) =
      Q * (θ.value t u * events P u) := by
  have c (i : Fin 6) : Continuous (kineticTest (masses i)) := by
    unfold kineticTest Collision.H
    fun_prop
  exact activated_balance P u hp θ t c (fun _ h => active_release h)

/-- Charge conservation also holds for square-integrable fibers that
need not themselves have finite total charge. -/
theorem charge (e : ℝ) :
    (∫ y, activated P hp θ t u y * charges e y.1 ∂Flight.Species.μ) = 0 := by
  have c (i : Fin 6) : Continuous (fun _ : Space => charges e i) := continuous_const
  refine (activated_balance P u hp θ t c (k := 0) ?_).trans (zero_mul _)
  intro y _
  change 2*e + 0 - (e+e) = 0
  ring

/-- Absolute integrability of the physical three-momentum source. -/
theorem activated_momentum_integrable :
    Integrable (fun y => activated P hp θ t u y • y.2) Flight.Species.μ := by
  have a := activated_integrable P u hp θ t (φ := fun _ x => ‖x‖)
    (fun _ => continuous_norm)
  refine a.norm.mono' ((Lp.stronglyMeasurable (activated P hp θ t u)).aestronglyMeasurable.smul
    (measurable_snd (α := Fin 6) (β := Space)).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_smul,norm_mul,norm_norm]

/-- Vector momentum conservation at every time and every fiber. -/
theorem activated_momentum :
    (∫ y, activated P hp θ t u y • y.2 ∂Flight.Species.μ) = (0:Space) := by
  apply ext_inner_left ℝ
  intro v
  rw [← integral_inner (activated_momentum_integrable P hp θ t u),inner_zero_right]
  simp_rw [real_inner_smul_right]
  have c (i : Fin 6) : Continuous (fun x : Space => ⟪v,x⟫) :=
    continuous_const.inner continuous_id
  refine (activated_balance P u hp θ t c (k := 0) ?_).trans (zero_mul _)
  intro y h
  unfold increment
  rw [← inner_add_right,← inner_add_right,(active_conserves h).1,sub_self]

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
