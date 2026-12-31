/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRapid

/-! # Uniform comparison of physical approximations along a sequence of angular rates -/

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
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

variable (d₀ : Loaded b W S w Λ) (L : ℝ) (hi : Rel.Collision.A + 7000 ≤ F)
  (G : ℝ → PhaseHilbert) {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}
open Spectrum (fee)

theorem Track.ready (z : Track a y α) (T : ℝ) (p : 0 < η) :
    ∀ᶠ j in atTop, ∀ {X}, Plan d₀ L hi G T η (y j) (α j) X →
      ∀ {K} (d : Physical d₀ L hi (α j) K),
      ∀ t ∈ Ioc (0:ℝ) (T/y j), ∀ γ > (0:ℝ), y j*(t+γ) ≤ T →
      ∀ᶠ n in atTop, Prepared d₀ G X T η γ t (y j) d n := by
  obtain ⟨σ,i,f⟩ := moving_near d₀ L hi p
  have l : Tendsto (fun j => T/y j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop z.high
  filter_upwards [l.eventually (gt_mem_nhds i.1)] with j₀ u X h _ d t ht γ g _
  have tend : Tendsto d.evolution.ε atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨d.evolution.thin,Eventually.of_forall d.evolution.pos⟩
  filter_upwards [h.drift d,f (α j₀) (z.pos j₀) d,initial_truncated d,tend.eventually
    (mismatch_near d₀.profile.data (z.pos j₀) g p),tend.eventually h.jump] with n r m k j b
  exact ⟨k,fun s e => r s ⟨e.1.le,e.2.le.trans ht.2⟩,
    fun s e => m s ⟨e.1.le,e.2.le.trans (ht.2.trans u.le)⟩ _ (add_pos e.1 g),
    fun s e => j s e.1.le,b⟩

def Tracks (y : ℕ → ℝ) (α : ℕ → Fin 6 → ℝ) : Prop :=
  ∀ T > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ n in atTop,
    SourceLayer d₀ L hi G T η (y n) (α n)

variable {L hi G}

theorem Track.compare_all (z : Track a y α) (hG : Tracks d₀ L hi G y α)
     (T : ℝ) (pt : 0 < T) (k : Budget b L hi K) (p : 0 ≤ K) (e : 0 < η) :
    ∀ᶠ i₀ in atTop,
      ∀ {X}, Plan d₀ L hi G (T+1) η (y i₀) (α i₀) X → ∀ {K'} (d : Physical d₀ L hi (α i₀) K'),
      ∀ t ∈ Ioc (0:ℝ) (T/y i₀), ∀ᶠ n in atTop,
      Angular.Bound (y i₀ • (⇑((d.evolution.run n).f t) - moving d₀ (α i₀) t) - X (y i₀*t))
        (((T+1) * fee K + 12) * η) := by
  obtain ⟨σ,u,f⟩ := small_time (4*K) zero_lt_one
  have l : Tendsto (fun i => T/y i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    z.high
  filter_upwards [hG _ (by positivity : 0 < T+1) _ e,z.ready d₀ L hi G (T+1) e,
    l.eventually (gt_mem_nhds u.1)]
    with i₀ f₀ c v X h _ d t b
  have q := z.py i₀
  have r := b.2.trans v.le
  have x := mul_pos b.1 e
  obtain ⟨γ,⟨i,g⟩,init,a'⟩ :=
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (inv_pos.mpr q))).and
      ((initial d₀ h.profile (z.pos i₀) (y i₀) x h.start).and
        (corrected_right d₀ h.profile (z.pos i₀) (y i₀) b.1.le x))).exists
  have l' : y i₀*(t+γ) ≤ T+1 := by
    rw [mul_add,mul_comm (y i₀) t]
    exact add_le_add ((le_div_iff₀ q).mp b.2)
      ((mul_le_mul_of_nonneg_left g q.le).trans_eq (mul_inv_cancel₀ q.ne'))
  have j := b.2.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) q.le)
  filter_upwards [c h d t ⟨b.1,j⟩ γ i l'] with n ready
  refine compare_scaled d₀ h.profile k p e (z.pos i₀) q ⟨b.1,r.trans u.2⟩ i l' ready
    (init _ ?_) a' ((show 4*t*K = t*(4*K) by ring).trans_le (f _ ⟨b.1.le,r⟩)) f₀
  rw [phase_at_zero]
  exact d₀.profile.data.law
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
