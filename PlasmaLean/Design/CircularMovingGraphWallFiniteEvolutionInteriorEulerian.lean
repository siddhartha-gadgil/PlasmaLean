/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorExtend

/-! # From local Eulerian data to nonstationary device motion -/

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

namespace Interior

variable {Ω K D : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B V : Space → Space} {x : Space}

variable {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

/-- An Eulerian solution with velocity zero on the collar automatically
has a Lagrangian realization with the prescribed initial velocity. -/
theorem System.realize (s : System Ω I B μ p ρ γ N U G) (a : LocalVelocity Ω K I U)
    (k : Convex ℝ I) (compact : IsCompact I) (h0 : 0 ∈ I) (d : UniqueDiffOn ℝ I)
    (inc : Ω ⊆ D) (cp : IsCompact (closure D))
    (w : EqOn (U 0) V Ω) (l : tsupport V ⊆ Ω) :
    ∃ P, Cell D B P μ p ρ γ I ∧ Material.velocity P 0 = V ∧
      ∀ t ∈ I, EqOn (spatialVelocity P t) (U t) Ω ∧
        EqOn (density (P t)) (N t) Ω ∧ EqOn (pushField (P t) B) (G t) Ω := by
  obtain ⟨S,P,h,f⟩ := a.flow compact
  refine ⟨P,s.cell h f k h0 d inc cp,?_,fun t ht =>
    ⟨f.spatial h ht,fun _ hx => (s.density_eq h f ht hx k h0).symm,
      fun _ hx => (s.magnetic_eq h f ht hx k h0).symm⟩⟩
  funext x
  by_cases m : x ∈ Ω
  · rw [f _ h0 _ m,h.start,Homeomorph.refl_apply,id_eq,w m]
  rw [h.velocity_outside h0 (d _ h0) (fun p => m (h.sub p)),
    image_eq_zero_of_notMem_tsupport (fun q => m (l q))]

end Interior

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}



namespace Interior

include u

/-- This reduction needs no prior particle map, magnetic transport
formula or inverse function hypotheses. The only dynamical input is the
existence of an Eulerian solution with velocity supported away from the
edge of its open patch. -/
theorem pulse_from_eulerian (pm : 0 < μ) (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ)
    {ε : ℝ} (pe : 0 < ε) :
    ∃ V : Space → Space, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      tsupport V ⊆ core v.R v.z ∧ V (circle 0) ≠ 0 ∧ fieldDiv V (circle 0) ≠ 0 ∧
      cost (core v.R v.z) μ ρ V < ε ∧
      ∀ {T : ℝ} {Ω S : Set Space} {n : ℝ → Space → ℝ} {X L : ℝ → Space → Space},
        0 < T → Ω ⊆ core v.R v.z → tsupport V ⊆ Ω → EqOn (X 0) V Ω →
        System Ω (Icc 0 T) v.F μ p ρ γ n X L → LocalVelocity Ω S (Icc 0 T) X →
        ∃ P : ℝ → Space ≃ₜ Space, Material.velocity P 0 = V ∧
          Solution v H W μ p q ρ σ γ (coupled P rest.shell) (Icc 0 T) ∧
          motionEnergy v μ ρ σ (coupled P rest.shell) 0 ∈ Ioo 0 ε ∧
          ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Icc 0 T ∧ P t (circle 0) ∈ core v.R v.z ∧
            t * (‖V (circle 0)‖ / 2) < ‖P t (circle 0) - circle 0‖ ∧
            density (P t) (P t (circle 0)) ≠ 1 := by
  obtain ⟨V,c,k,l,a,d,e,z⟩ := pulse_data u pm pr ps pg pe
  refine ⟨V,c,k,l,a,d,e,?_⟩
  intro T Ω S n X L pt inc sub w sol h
  obtain ⟨P,cell,r,_⟩ := sol.realize h (convex_Icc 0 T) isCompact_Icc
    (left_mem_Icc.mpr pt.le) (uniqueDiffOn_Icc pt) inc v.dom.ci w sub
  exact ⟨P,r,z pt cell r⟩

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
