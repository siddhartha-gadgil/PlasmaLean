/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterVacuum

/-! # Stationary material and spatial traces at the outer torus -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}


theorem differentiable_interval (a : IsPreconnected I) (r : I.Nontrivial) :
    UniqueDiffOn ℝ I := by
  intro t ht
  obtain ⟨s,hs,k⟩ := r.exists_ne t
  rcases k.lt_or_gt with b|b
  · exact (uniqueDiffOn_Icc b t (right_mem_Icc.mpr b.le)).mono (a.ordConnected.out hs ht)
  exact (uniqueDiffOn_Icc b t (left_mem_Icc.mpr b.le)).mono (a.ordConnected.out ht hs)

variable (pm : 0 < μ) (pq : q < p) (p₀ : 0 ≤ q)
    (w : Solution v H W μ p q ρ σ γ m I) (hn : IsPreconnected I) (z : 0 ∈ I)
    (h : ∀ t ∈ I, ∃ r, Radial (core v.R v.z) (core v.S v.w) m t r)
include u pm pq p₀ w hn z h


theorem gradient (ht : t ∈ I) (hx : x ∈ range (Forms.torusMap v.S v.w)) :
    Material.F m.shell t x = ContinuousLinearMap.id ℝ Space := by
  obtain ⟨U,o,s,f⟩ := (fixed_interface u pm pq p₀ w hn z h ht).2.2
  have g : ContDiff ℝ 2 (m.shell t) :=
    w.motion.shell.comp (contDiff_const.prodMk contDiff_id)
  let A := U ∩ (closure (core v.R v.z))ᶜ
  have k : IsOpen A := o.inter isClosed_closure.isOpen_compl
  have e : EqOn (m.shell t) id (A ∩ core v.S v.w) :=
    fun _ y => f ⟨y.1.1,y.2,fun j => y.1.2 (subset_closure j)⟩
  have d : EqOn (fderiv ℝ (m.shell t)) (fun _ => ContinuousLinearMap.id ℝ Space)
      (A ∩ core v.S v.w) := fun _ j =>
    (e.eventuallyEq_of_mem ((k.inter v.dom.oo).mem_nhds j)).fderiv_eq.trans fderiv_id
  have b := (Faces.last u).subset hx
  have m : x ∈ A := ⟨s b,fun i => pathComponentIn_subset (v.nested i) hx⟩
  exact d.closure (g.continuous_fderiv (by norm_num)) continuous_const
    (k.inter_closure ⟨m,frontier_subset_closure b⟩)

theorem trace (ht : t ∈ I) (hx : x ∈ range (Forms.torusMap v.S v.w)) :
    density (m.shell t) x = 1 ∧ pushField (m.shell t) v.G x = v.G x := by
  have n := (fixed_interface u pm pq p₀ w hn z h ht).1 hx
  have d : (m.shell t).symm x = x := (m.shell t).symm_apply_eq.mpr n.symm
  have g := gradient u pm pq p₀ w hn z h ht hx
  unfold Material.F at g
  rw [density,pushField,d,g]
  simp [ContinuousLinearMap.det]

/-- Velocity and its full spatial gradient vanish at every time, endpoints
included. Acceleration also vanishes there. A singleton interval would
determine the positions alone. -/
theorem trace_rates (n : I.Nontrivial) (ht : t ∈ I)
    (hx : x ∈ range (Forms.torusMap v.S v.w)) :
    spatialVelocity m.shell t x = 0 ∧ fderiv ℝ (spatialVelocity m.shell t) x = 0 ∧
    spatialAcceleration m.shell t x = 0 := by
  have d := differentiable_interval hn n
  have a (s) (hs : s ∈ I) : m.shell s x = x :=
    (fixed_interface u pm pq p₀ w hn z h hs).1 hx
  have b : (m.shell t).symm x = x := (m.shell t).symm_apply_eq.mpr (a t ht).symm
  have e (s) (hs : s ∈ I) : Material.velocity m.shell s x = 0 := by
    have f : HasDerivWithinAt (fun y => m.shell y x) 0 I s :=
      (hasDerivWithinAt_const s I x).congr a (a s hs)
    exact ((rate_R w.motion.shell s x).hasDerivWithinAt.derivWithin (d _ hs)).symm.trans
      (f.derivWithin (d _ hs))
  refine ⟨by rw [spatialVelocity,Function.comp_apply,b,e _ ht],?_,?_⟩
  · have q {s} (hs : s ∈ I) := gradient u pm pq p₀ w hn z h hs hx
    have f : HasDerivWithinAt (fun s => Material.F m.shell s x) 0 I t :=
      (hasDerivWithinAt_const t I (ContinuousLinearMap.id ℝ Space)).congr
        (fun _ hs => q hs) (q ht)
    have g : Fdot m.shell t x = 0 :=
      ((rate_F w.motion.shell t x).hasDerivWithinAt.derivWithin (d _ ht)).symm.trans
        (f.derivWithin (d _ ht))
    have j : 0 < Material.J m.shell t x := by
      rw [Material.J,q ht]
      simp [ContinuousLinearMap.det]
    have i := spatial_gradient w.motion.shell j
    rw [a t ht,g] at i
    exact i
  have f : HasDerivWithinAt (fun s => Material.velocity m.shell s x) 0 I t :=
    (hasDerivWithinAt_const t I (0:Space)).congr e (e t ht)
  rw [spatialAcceleration,Function.comp_apply,b]
  exact ((rate_velocity w.motion.shell t x).hasDerivWithinAt.derivWithin (d _ ht)).symm.trans
    (f.derivWithin (d _ ht))

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
