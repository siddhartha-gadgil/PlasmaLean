/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumPlan
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedStaticFree
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveReady

/-! # Separating the moving angular orbit on the observation clock -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure
namespace Spectrum

variable {a : Spectrum} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
    {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

open Discrepancy.Comparison

theorem Path.static (h : a.Path R y α) (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (T : ℝ) (p : 0 < η) :
    ∀ᶠ n in atTop, ∀ t > (0:ℝ), y n*t ≤ T →
      Angular.Bound (Mixed.moving d₀ (α n) t - Exposure.moving d₀ (α n 1) t) η ∧
      Angular.Bound (transport d₀ (Mixed.moving d₀ (α n) t) -
        transport d₀ (Exposure.moving d₀ (α n 1) t)) η := by
  obtain ⟨τ,u,o⟩ := static_six d₀.profile.data (magnetic_cont d₀) p
  have g : Tendsto (fun n => (1+2*R)/y n*T) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (show Tendsto (fun n => (1+2*R)/y n) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop h.high).mul_const T
  filter_upwards [g.eventually (gt_mem_nhds u)] with n b t l e
  have q : Mixed.Band R (fun _ => ‖α n‖) (α n 1) (α n) :=
    ⟨h.pos n,rfl,h.left n,h.right n,fun i _ => (le_abs_self _).trans (norm_le_pi_norm (α n) i)⟩
  have m := q.fuels_le
  rw [← Mixed.moving_fuels d₀ (α n),m.remove d₀ t,m.remove_transport d₀ t]
  refine o _ m.others_pos t l.le ?_
  refine (mul_le_mul_of_nonneg_right m.others_bound l.le).trans ?_
  have r := (h.pos n 0).trans (h.left n)
  have py := h.py n
  have f := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (1+2*R)/y n)
  rw [← mul_assoc,div_mul_cancel₀ _ py.ne'] at f
  exact f.trans b.le

variable (d₀ : BalancedPulse b W S w Λ L F hi rate) (G : ℝ → PhaseHilbert)
theorem Path.ready (z : a.Path R y α) (T : ℝ) (p : 0 < η) :
    ∀ᶠ j in atTop, ∀ {X}, Plan d₀ G T η (y j) (α j) X →
      ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock (α j)),
      ∀ t ∈ Ioc (0:ℝ) (T/y j), ∀ γ > (0:ℝ), y j*(t+γ) ≤ T →
      ∀ᶠ n in atTop, Prepared d₀ G X T η γ t (y j) d n := by
  obtain ⟨σ,i,f⟩ := Mixed.moving_near d₀ (half_pos p)
  have l : Tendsto (fun j => T/y j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop z.high
  filter_upwards [z.static d₀ T (half_pos p),l.eventually (gt_mem_nhds i.1)]
    with j₀ a₀ u X h d t ht γ g w
  have tend : Tendsto d.evolution.ε atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨d.evolution.thin,Eventually.of_forall d.evolution.pos⟩
  filter_upwards [h.drift d,f (α j₀) (z.pos j₀) d,initial_truncated d,tend.eventually
    (mismatch_near d₀.profile.data (z.pos j₀) g p),tend.eventually h.jump] with n r m k j b
  have v (s : ℝ) (e : s ∈ Ioo (0:ℝ) t) :=
    a₀ _ (add_pos e.1 g)
      ((mul_le_mul_of_nonneg_left (add_le_add_left e.2.le γ) (z.py j₀).le).trans w)
  refine ⟨k,fun s e => r s ⟨e.1.le,e.2.le.trans ht.2⟩,
    fun s e => (v s e).1.mono (half_le_self p.le),?_,fun s e => j s e.1.le,b⟩
  intro s e
  have q := m s ⟨e.1.le,e.2.le.trans (ht.2.trans u.le)⟩ _ (add_pos e.1 g)
  simpa only [sub_add_sub_cancel,add_halves] using q.add (v s e).2

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
