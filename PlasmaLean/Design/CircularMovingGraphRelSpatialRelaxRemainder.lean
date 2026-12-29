/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxBalance

/-! # Residual cost of a fixed harmonic in the actual pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Rel.Kernel.Local.Reaction Rel.Transfer Rel.Average Sample Transport
open Conduction.Transit.Heat

variable {a h : Space → ℝ} {B M t : ℝ} {i : Fin 6}

variable {τ b c ε tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)

variable {r} {V₀ E₀ G D J : ℝ} (w : Window) (n : ℕ) (E : Space)

theorem Window.probe (m : ℝ) (hm : 0 < m) :
    ∃ D, 0 ≤ D ∧ Probe (w.component n m E) D := by
  have c := w.component_smooth n hm E
  have k := w.component_compact n m E
  obtain ⟨A,f⟩ := k.exists_bound_of_continuous c.continuous
  obtain ⟨B,g⟩ := (k.fderiv ℝ).exists_bound_of_continuous (c.continuous_fderiv (by simp))
  exact ⟨max A B,(norm_nonneg _).trans ((f 0).trans (le_max_left _ _)),c,
    fun p => (f p).trans (le_max_left _ _),fun p => (g p).trans (le_max_right _ _)⟩

theorem Window.support (m : ℝ) : tsupport (w.component n m E) ⊆ closedBall 0 (2*w.R) := by
  refine closure_minimal ?_ isClosed_closedBall
  intro p hp
  rw [mem_closedBall_zero_iff]
  exact le_of_not_gt fun h => hp (w.component_large n h.le)

def residual (e G M B D Y V₀ E₀ J : ℝ) (i : Fin 6) :=
  sourcePrice B J D Y * V₀ + flowPrice e G M B D Y i * (2*V₀+E₀)

theorem remainder (j : Budget r V₀ E₀) (ht : t ∈ Icc (0:ℝ) 10)
    (q : Probe a B) (pb : 0 ≤ B) (kd : Probe (w.component n (masses i) E) D) (pd : 0 ≤ D)
    (sub : tsupport a ⊆ collar d.v Λ 23) (g : LaunchCap.Bounds d.v d.H G)
    (pm : 0 ≤ P.A+10*N) (pj : 0 ≤ J)
    (cap : ∀ L v, Planar.Kinetic.Packed P (P.A+10*N) L v →
      ∀ᵐ y ∂Species.μ, ‖rawLaw d.a.p P v y‖ ≤ J) :
    let h := fun m => w.component m (masses i) E
    |rateOf r i a (h n) t + w.strength (α i) *
      (moment i a (h n) r.cells t - moment i a (h (n+1)) r.cells t)| ≤
      residual (chargeUnit ε) G (P.A+10*N) B D (2*w.R) V₀ E₀ J i * Λ^2 := by
  intro h
  have ka : HasCompactSupport a := (collar_compact d.v j.size 23).of_isClosed_subset
    (isClosed_tsupport _) sub
  have c (x) := cap L (r.cells t x) ⟨pm,r.traces.box t x,r.traces.fuel t x,
    r.traces.support t x⟩
  have y := w.support n E (masses i)
  have l := j.source ht q pb kd pd sub y pj c i
  have o := j.motion ht q pb kd pd sub y g pm i
  rw [rateOf,Conduction.Transit.Heat.evolution,integrated_diffusion r w n E q ka i ht,neg_mul,
    add_assoc,add_assoc,neg_add_cancel,add_zero,residual,add_mul,← Real.norm_eq_abs]
  exact (norm_add_le _ _).trans (add_le_add l o)

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
