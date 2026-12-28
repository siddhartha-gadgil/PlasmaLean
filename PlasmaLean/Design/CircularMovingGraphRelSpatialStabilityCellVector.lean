/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCapStep

/-! # Auxiliary global Lipschitz fields agreeing on the allowed cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

namespace Invariance


variable {a : Rel.Kernel.Preparation} {c ρ T : ℝ} {z : Rel.Kernel.Zone a c ρ}
    {s : Sensors} {P : Parameters} {N L t : ℝ} {u : Cell}

def vector (a : Rel.Kernel.Preparation) (s : Sensors) (P : Parameters) (t : ℝ) (u : Cell) :=
  combined P (s.theta a.p) (s.gain a.p P) t u - (P.loss+Sensors.shift P) • u

theorem continuous_vector (a : Rel.Kernel.Preparation) (s : Sensors) (P : Parameters) :
    Continuous (fun z : ℝ × Cell => vector a s P z.1 z.2) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t u v, ‖vector a s P t u-vector a s P t v‖ ≤ C*‖u-v‖ := by
  obtain ⟨_,_,⟨j⟩⟩ := reaction_term P (s.theta a.p) 0
  let r := j.add (s.term a.p P 0)
  let d := P.loss+Sensors.shift P
  refine ⟨r.joint.sub (by fun_prop : Continuous (fun z : ℝ × Cell => d • z.2)),r.K+‖d‖,by positivity,?_⟩
  intro t u v
  unfold vector
  rw [sub_sub_sub_comm,← smul_sub,add_mul]
  apply (norm_sub_le ..).trans
  apply add_le_add
  · exact (r.lip t).norm_sub_le _ _
  rw [norm_smul]

theorem vector_ae (a : Rel.Kernel.Preparation) (s : Sensors) (P : Parameters) (t : ℝ) (u : Cell) :
    ∀ᵐ y ∂Species.μ, vector a s P t u y =
      combined P (s.theta a.p) (s.gain a.p P) t u y - (P.loss+Sensors.shift P)*u y := by
  filter_upwards [Lp.coeFn_sub (combined P (s.theta a.p) (s.gain a.p P) t u)
    ((P.loss+Sensors.shift P) • u),Lp.coeFn_smul (P.loss+Sensors.shift P) u] with y i j
  rw [vector,i,Pi.sub_apply,j]
  rfl

theorem physical (a : Rel.Kernel.Preparation) (t : ℝ) (b : Box s.v.M u)
    (j : Ceiling fuels P.A u) (f : s.w.χ = Transfer.Window.alphaGate)
    (h : ∀ p ∈ closedBall (0:Space) L, s.v.χ p = 1) (k : confined L u) :
    ⇑(vector a s P t u) =ᵐ[Species.μ] Transfer.rawLaw a.p P u := by
  have g : ∀ᵐ y ∂Species.μ, s.v.χ y.2 * u y = u y := by
    filter_upwards [k] with y w
    by_cases i : y.2 ∈ closedBall (0:Space) L
    · rw [h _ i,one_mul]
    rw [w i,mul_zero]
  filter_upwards [vector_ae a s P t u,combined_eq P (s.theta a.p) (Sensors.shift P)
    j (s.gain a.p P) t,s.law_eq a.p P t b,s.raw_eq a.p P b j f g] with y i m n w
  exact i.trans (m.trans (n.trans w))

theorem agree (a : Rel.Kernel.Preparation) {s' : Sensors} {P' : Parameters}
    (hc : P'.c = P.c) (hq : P'.q = P.q) (ha : P.A ≤ P'.A)
    (b : Box s.v.M u) (b' : Box s'.v.M u) (j : Ceiling fuels P.A u)
    (f : s.w.χ = Transfer.Window.alphaGate) (f' : s'.w.χ = Transfer.Window.alphaGate)
    (h : ∀ p ∈ closedBall (0:Space) L, s.v.χ p = 1)
    (h' : ∀ p ∈ closedBall (0:Space) L, s'.v.χ p = 1) (k : confined L u) (t : ℝ) :
    vector a s' P' t u = vector a s P t u := by
  have j' : Ceiling fuels P'.A u := j.mono fun _ z l => ⟨(z l).1,(z l).2.trans ha⟩
  have r : Transfer.rawLaw a.p P' u = Transfer.rawLaw a.p P u := by
    cases P
    cases P'
    simp only at hc hq
    subst_vars
    rfl
  apply Lp.ext
  exact (physical a t b' j' f' h' k).trans ((EventuallyEq.of_eq r).trans
    (physical a t b j f h k).symm)

end Invariance

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
