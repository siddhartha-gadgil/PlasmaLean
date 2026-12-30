/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedForces
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedStaticFree

/-! # Preparing the trial on the short exposure interval -/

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


namespace Mixed

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {X : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

open Discrepancy.Comparison

theorem prepare (R T : ℝ) (p : 0 < η) :
    ∀ᶠ y : ℝ in atTop, ∀ {Q : ℝ → ℝ} {α}, Band R Q y α →
      ∀ {X}, Plan d₀ T η y α X → ∀ d : BalancedPulse b W S w Λ L F hi (clock α),
      ∀ t ∈ Ioc (0:ℝ) (T/y), ∀ γ > (0:ℝ), y*(t+γ) ≤ T →
      ∀ᶠ n in atTop, Prepared d₀ X T η γ t y d n := by
  obtain ⟨σ,i,f⟩ := moving_near d₀ (half_pos p)
  have l : Tendsto (fun y : ℝ => T/y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [static_free d₀ (R:=R) T (half_pos p),eventually_gt_atTop 0,
    l.eventually (gt_mem_nhds i.1)] with y a py u Q α z X h d t ht γ g w
  have tend : Tendsto d.evolution.ε atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨d.evolution.thin,Eventually.of_forall d.evolution.pos⟩
  filter_upwards [h.drift d,f α z.pos d,initial_truncated d,tend.eventually
    (mismatch_near d₀.profile.data z.pos g p),tend.eventually h.jump] with n r m k j b
  have v (s : ℝ) (e : s ∈ Ioo (0:ℝ) t) :=
    a α z _ (add_pos e.1 g)
      ((mul_le_mul_of_nonneg_left (add_le_add_left e.2.le γ) py.le).trans w)
  refine ⟨k,fun s e => r s ⟨e.1.le,e.2.le.trans ht.2⟩,
    fun s e => (v s e).1.mono (half_le_self p.le),?_,fun s e => j s e.1.le,b⟩
  intro s e
  have q := m s ⟨e.1.le,e.2.le.trans (ht.2.trans u.le)⟩ _ (add_pos e.1 g)
  simpa only [sub_add_sub_cancel,add_halves] using q.add (v s e).2

end Mixed


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
