/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveSplit
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationProfile

/-! # Transient Maxwell field at fixed scale for arbitrary rates -/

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

open Onset.Relaxation

/-- The self-field increment divided by elapsed time. The coil field is
independent of time and therefore cancels in the increment. -/
def velocity (r : Physical d L hi α K) (t : ℝ) :=
  let A := field v d.width d.length
  t⁻¹ • (forced A (fun s => -r.evolution.J s) t - A)

theorem velocity_eq (r : Physical d L hi α K) (p : 0 ≤ t) :
    velocity r t = t⁻¹ • forced 0 (fun s => -r.evolution.J s - -entry d) t := by
  have i := r.evolution.whole.timeInt
  have a := forced_difference (u:=field v d.width d.length) (v:=field v d.width d.length)
    (t:=t) (g:=fun s => -r.evolution.J s) (j:=fun _ => -entry d)
    i.neg.intervalIntegrable intervalIntegrable_const
  rw [hold d p,sub_self] at a
  exact congrArg (t⁻¹ • ·) a

theorem uniform_profile (d : Loaded b W S w Λ) (h : b.Q ≤ L)
    (hi : Rel.Collision.A + 7000 ≤ F) :
    ∃ C > (0:ℝ), ∀ δ > (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K),
    ∀ t ∈ Ioc (0:ℝ) σ,
      ‖velocity r t - Relaxation.profile d.profile.data (α 0*t) (α 2*t)‖ ≤
        C*t + δ * min 1 ((α 0+α 2)*t) := by
  obtain ⟨σ,h,K,p,k⟩ := current_uniform d h hi
  refine ⟨K,p,?_⟩
  intro δ i
  obtain ⟨a,q,g⟩ := free_deficit d.profile.data i
  refine ⟨min σ a,⟨lt_min h.1 q,(min_le_left ..).trans h.2⟩,?_⟩
  intro α hp K₀ r t ht
  rw [velocity_eq r ht.1.le,profile_scaled d.profile.data ht.1 hp]
  refine propagated_error ht.1
    (r.evolution.whole.timeInt.neg.intervalIntegrable.sub intervalIntegrable_const)
    ((interval d.profile.data 0 (hp 0) ht.1.le).add
      (interval d.profile.data 2 (hp 2) ht.1.le)) ?_
  have j : Ioc (0:ℝ) t ⊆ Ioc 0 σ := Ioc_subset_Ioc_right (ht.2.trans (min_le_left ..))
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset j (k α hp r)] with s hs y
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (MaxwellGroup.free (t-s) (Relaxation.deficit d.profile.data α s)) _).trans
    (add_le_add ?_ (g α hp t (Ioc_subset_Ioc_right (min_le_right ..) ht) s hs))
  rw [← map_sub,(MaxwellGroup.free _).norm_map,Relaxation.deficit,response_pair d.profile.data hp hs.1.le]
  have v := mul_le_mul_of_nonneg_left y (norm_nonneg s)
  rw [← norm_smul,smul_sub,smul_inv_smul₀ hs.1.ne',
    Real.norm_of_nonneg hs.1.le] at v
  rw [← neg_sub',neg_smul,← neg_sub',norm_neg]
  exact v.trans (by rw [mul_comm s]; exact mul_le_mul_of_nonneg_left hs.2 p.le)

theorem relative_profile (d : Loaded b W S w Λ) (h : b.Q ≤ L)
    (hi : Rel.Collision.A + 7000 ≤ F) {δ : ℝ}
    (p : 0 < δ) :
    ∃ N > (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → N ≤ α 0+α 2 →
    ∀ {K} (r : Physical d L hi α K),
    ∀ t ∈ Ioc (0:ℝ) σ,
      ‖velocity r t - Relaxation.profile d.profile.data (α 0*t) (α 2*t)‖ ≤
        δ * min 1 ((α 0+α 2)*t) := by
  obtain ⟨K,k,g⟩ := uniform_profile d h hi
  obtain ⟨σ,y,f⟩ := g _ (half_pos p)
  refine ⟨K/(δ/2),by positivity,min σ ((δ/2)/K),
    ⟨lt_min y.1 (by positivity),(min_le_left ..).trans y.2⟩,?_⟩
  intro α a j K₀ r t ht
  have z := f α a r t (Ioc_subset_Ioc_right (min_le_left ..) ht)
  have u : K*t ≤ δ/2 * min 1 ((α 0+α 2)*t) := by
    rw [mul_min_of_nonneg _ _ (half_pos p).le,mul_one,← mul_assoc]
    exact le_min (by rw [mul_comm];exact (le_div_iff₀ k).mp (ht.2.trans (min_le_right ..)))
      (mul_le_mul_of_nonneg_right ((div_le_iff₀' (half_pos p)).mp j) ht.1.le)
  linarith only [z,u]

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
