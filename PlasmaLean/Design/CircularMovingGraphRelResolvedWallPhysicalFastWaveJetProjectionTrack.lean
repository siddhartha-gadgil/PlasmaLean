/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRuns

/-! # Weak phase passage at unbounded observation rates -/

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

variable {G : ℝ → PhaseHilbert} {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}
open Spectrum (fee)

theorem Track.current_scaled (d₀ : Loaded b W S w Λ)
    (z : Track a y α) (hG : Tracks d₀ L hi G y α)
    (h : b.Q ≤ L) (k : Budget b L hi K) (p : 0 ≤ K) (e : 0 < η) (u₀ : 0 < T) :
    ∀ᶠ i₀ in atTop,
      ∀ {X}, Plan d₀ L hi G (T+1) η (y i₀) (α i₀) X →
      ∀ {K'} (r : Physical d₀ L hi (α i₀) K'),
      ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (T/y i₀)),
        ‖y i₀ • (r.evolution.J t - entry d₀) -
          (y i₀*t) • pulseSlope d₀.profile.data (α i₀) t -
          Exposure.current (chargeUnit ε) L (pack (X (y i₀*t)))‖ ≤
          Spectrum.trialCost (chargeUnit ε) L T K * η := by
  have l : Tendsto (fun i => T/y i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop z.high
  filter_upwards [z.compare_all d₀ hG T u₀ k p e,
    l.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 10))] with i₀ c b X v _ r
  have j : Ioc (0:ℝ) (T/y i₀) ⊆ Ioc 0 10 := Ioc_subset_Ioc_right b.le
  have U := ae_restrict_of_ae_restrict_of_subset j
    (r.weak_frames.and (r.traces.slices.and r.evolution.whole.current))
  filter_upwards [U,ae_restrict_mem measurableSet_Ioc] with t m ht
  obtain ⟨g,k,e'⟩ := m
  have i := j ht
  let d := d₀
  let α := α i₀
  have p : ∀ i, 0 ≤ α i := z.pos i₀
  obtain ⟨f,m,u⟩ := g
  have a : ∀ᵐ x, ∀ᵐ y ∂Species.μ, f (x,y) = r.cells t x y :=
    (r.identify (Ioc_subset_Icc_self i) m).mono fun _ v => v.symm
  have s := defect_mem d.profile.data p i.1.le (r.frame_mem m)
  have b := (r.frame_mem m).sub
    (angular_memLp d.profile.data (cubic_measurable _) (cubic_nonneg p) 2 i.1.le)
  have n := lower_quotient (t:=y i₀) (r.frame_mem m)
    (angular_memLp d.profile.data (cubic_measurable _) (cubic_nonneg p) 2 i.1.le)
    (v.profile.test (y i₀*t)).mem (Eventually.of_forall fun j =>
      (Onset.l1_box ((r.evolution.run (r.evolution.z j)).full.evolution.box t
        (Ioc_subset_Icc_self i))).1) u (by unfold fee; positivity)
    (r.evolution.sample.mono.tendsto_atTop.eventually (c v r t ht))
  suffices eq : t⁻¹ • (r.evolution.J t - entry d) =
      pulseSlope d.profile.data α t + toCurrent (chargeUnit ε) L
        (Onset.defect x (chargeUnit ε) (J.state w Λ (S (w/Λ))) α t f) by
    have a := congrArg (t • ·) eq
    rw [smul_inv_smul₀ i.1.ne',smul_add] at a
    change _ = _ + t • toCurrent (chargeUnit ε) L
      (t⁻¹ • (f - moving d α t)) at a
    erw [read_mul _ _ _ b,smul_inv_smul₀ i.1.ne'] at a
    have A := current_gap (chargeUnit ε) L (v.profile.test (y i₀*t)).mem n
    erw [read_mul _ _ _ b] at A
    rw [a,smul_add,mul_smul,add_sub_cancel_left]
    exact A.trans_eq (by unfold Spectrum.trialCost; ring)
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul t⁻¹ (r.evolution.J t - entry d),
    Lp.coeFn_sub (r.evolution.J t) (entry d),
    Lp.coeFn_add (pulseSlope d.profile.data α t) (toCurrent (chargeUnit ε) L _),pulseSlope_ae d.profile.data p i.1,
    toCurrent_eq (chargeUnit ε) L s,Onset.sections s,a,k,e',present d,
    Species.current_eq masses (charges (chargeUnit ε)) masses_pos d.profile.data.total,
    Measure.ae_ae_of_ae_prod d.profile.data.law,
    (Species.weighted_int masses (charges (chargeUnit ε)) masses_pos
      d.profile.data.total).prod_right_ae] with z g w₀ y v u q o b₁ b₂ b₃ b₄ b₅ b₆
  unfold Transport.stateAt at b₁
  rw [g,Pi.smul_apply,w₀,Pi.sub_apply,b₂,b₃,b₄,y,Pi.add_apply,v,u,Pulse.sourceMoment,← b₁]
  exact integrated_split d.profile.data (margin h) p i.1 _ o (r.traces.support t z) b₅ b₆ q
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
