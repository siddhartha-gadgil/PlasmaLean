/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveCurrentSlope
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltClockMaxwell

/-! # Fixed-geometry field response at arbitrary nonnegative rates -/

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

/-- The launch self-field is subtracted before dividing by time squared. -/
def normalizedChange (r : Physical d L hi α K) (t : ℝ) :=
  let A := field v d.width d.length
  (-2:ℝ) • ((t^2)⁻¹ • (forced A (fun s => -r.evolution.J s) t - A))

theorem normalized_estimate (r : Physical d L hi α K)
    {B : MaxwellGroup.State} {C : ℝ} (ht : 0 < t) (h : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) t),
      ‖MaxwellGroup.free (t-s) (s⁻¹ • (r.evolution.J s - entry d)) - B‖ ≤ C) :
    ‖normalizedChange r t - B‖ ≤ C := by
  have i := r.evolution.whole.timeInt
  have a := forced_difference (u:=field v d.width d.length) (v:=field v d.width d.length)
    (t:=t) (g:=fun s => -r.evolution.J s) (j:=fun _ => -entry d)
    i.neg.intervalIntegrable intervalIntegrable_const
  rw [hold d ht.le,sub_self] at a
  have j := retarded_estimate ht i h
  have y : ‖(-2:ℝ) • ((t^2)⁻¹ • forced 0
      (fun s => -r.evolution.J s - -entry d) t - (2:ℝ)⁻¹ • (-B))‖ ≤ C := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left j (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  rw [smul_sub,smul_smul (-2:ℝ) (2⁻¹:ℝ),show (-2:ℝ)*2⁻¹ = -1 by norm_num,neg_one_smul,neg_neg] at y
  unfold normalizedChange
  dsimp only
  rwa [a]

/-- The first current slope, or minus twice the quadratic field coefficient.
Only the deuterium and electron rates appear in the angular term. -/
def coefficient (r : Physical d L hi α K) (s t : ℝ) : MaxwellGroup.State :=
  s • scatter d.profile.data 0 + t • scatter d.profile.data 2 + baseline r

/-- The scale of validity here depends on all six rates, even for this
affine coefficient. There is no lower bound on any of the rates. -/
theorem field_six (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L) {δ : ℝ} (p : 0 < δ) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K),
    ∀ t > (0:ℝ), Angular.six α * t ≤ c →
      ‖normalizedChange r t - coefficient r₀ (α 0) (α 2)‖ ≤ δ * (1+α 0+α 2) := by
  obtain ⟨σ,j,a⟩ := current_six r₀ m (half_pos p)
  obtain ⟨c,q,e⟩ := pulseSlope_near d.profile.data p
  obtain ⟨u,y,k⟩ := near_right
    ((free_cont (baseline r₀)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (half_pos p)
  refine ⟨min σ (min c u),⟨lt_min j.1 (lt_min q y),(min_le_left ..).trans j.2⟩,?_⟩
  intro α hp K r t pt ht
  have x := zero_le_one.trans (six_one hp)
  have b := le_mul_of_one_le_left pt.le (six_one hp)
  obtain ⟨i,m,w⟩ := by simpa only [le_min_iff] using ht
  have sub : Ioc (0:ℝ) t ⊆ Ioc 0 10 :=
    Ioc_subset_Ioc_right (b.trans (i.trans (j.2.trans (by norm_num))))
  refine normalized_estimate r pt ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (a α hp r),
    ae_restrict_mem measurableSet_Ioc] with s f hs
  have f' := f ((mul_le_mul_of_nonneg_left hs.2 x).trans i)
  have g := e α hp t pt ((mul_le_mul_of_nonneg_right (six_le α) pt.le).trans m) s hs
  have h := k (t-s) ⟨sub_nonneg.mpr hs.2,(sub_le_self t hs.1.le).trans (b.trans w)⟩
  rw [free_zero] at h
  rw [pulseSlope_zero] at g
  let P := pulseSlope d.profile.data α s + baseline r₀
  refine (norm_sub_le_norm_sub_add_norm_sub _ (MaxwellGroup.free (t-s) P) _).trans ?_
  rw [← map_sub,(MaxwellGroup.free _).norm_map]
  have z : ‖MaxwellGroup.free (t-s) P - coefficient r₀ (α 0) (α 2)‖ ≤ δ*(α 0+α 2)+δ/2 := by
    rw [show P = _ + _ from rfl,map_add,coefficient,add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add g h)
  exact (add_le_add f' z).trans_eq (by ring)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
