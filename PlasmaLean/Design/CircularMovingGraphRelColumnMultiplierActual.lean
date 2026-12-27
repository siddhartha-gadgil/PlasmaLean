/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierFactor
public import PlasmaLean.Design.CircularMovingGraphRelColumnAdjointFieldLaw

/-! # Uniform choices of actual adjoint multipliers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Multiplier

open Absorption
open Change.Harmonic

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {η P₀ A C B α : ℝ} {v : ℝ → ℝ} {G : (ℝ × ℝ) × Space → ℝ}

theorem slab_bound {F : ℝ × ℝ → Space} (t : 0 < T) (cf : Continuous F)
    (h : ∀ᵐ x ∂Planar.slab T, ‖F x‖ ≤ B) :
    ∀ s ∈ Icc 0 T, ∀ z, ‖F (s,z)‖ ≤ B := by
  intro s hs z
  have u : (fun v => max ‖F (v,z)‖ B) =ᵐ[volume.restrict (Ioc 0 T)] fun _ => B := by
    filter_upwards [Measure.ae_ae_of_ae_prod h] with v hv
    have e : (fun x => max ‖F (v,x)‖ B) =ᵐ[volume] fun _ => B :=
      hv.mono fun _ hx => max_eq_right hx
    exact congrFun (Measure.eq_of_ae_eq e (by fun_prop) continuous_const) z
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at u
  exact max_eq_right_iff.mp
    (Measure.eqOn_Icc_of_ae_eq volume t.ne u (by fun_prop) continuousOn_const hs)

structure Ready (i : Fin 6) (η P₀ A C : ℝ) (v : ℝ → ℝ)
    (G : (ℝ × ℝ) × Space → ℝ) : Prop extends Factor T P₀ A v G where
  minor : ∀ t ∈ Icc 0 T, ∀ y : Y, 3/4 * (beta y.1 * v ‖y.2‖) ≤ G ((t,y.1),y.2)
  estimate : ∀ᵐ x ∂Planar.slab T, ∀ q : Space, 0 < ‖q‖ → ‖q‖ ≤ P₀ →
    |applied r i G x q| ≤ beta x.2 * v ‖q‖ * (C * (1 + strip η x / η))

theorem corrected (i : Fin 6) (p : 0 < α) (law : ∀ s, 0 < s → angle i s = α/s^3)
    (P₀ : ℝ) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ ε : ℝ, η ≤ ε → ∃ G, Ready r i η P₀ A C (w ε) G := by
  obtain ⟨B,q,g,u⟩ := actual_adjoint r i p law P₀
  have c := g.bound_pos
  refine ⟨2*g.C^2,2*(g.bound+2),by positivity,by positivity,fun η h l ε a => ?_⟩
  obtain ⟨F,cf,m⟩ := u η h l
  have b := slab_bound r.pt cf.continuous (B:=B) (m.mono fun _ hx => hx.1)
  exact ⟨_,corrected_factor g ε q cf b,
    fun t ht y => (g.sandwich ε (b t ht y.1) y.2).1,
    m.mono fun _ hx => hx.2.2 ε a⟩

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
