/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftOrder

/-! # Uniform visitation estimates across the four thermal species -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l A C : ℝ}
    {Q : Fin 4 → Measure Book}

open WallDiffusion.Touch Fast
variable {G V J₀ : Set Space} {s t n R σ : ℝ}

/-- Raw mass of visiting paths. Every entrant
is counted at most once for a given target. -/
def Visit (r : Physical d L hi α K) (U : Set Space) (i : Fin 4) (a A η : ℝ) :=
  ∀ Q : Fin 4 → Measure Book, (∀ i, Process (domain b.R Λ) r.system i (Q i)) →
    arrivals (Q i) U ∈ Icc (a * η) (A * η)

theorem Visit.mono {r : Physical d L hi α K} {a a' A' : ℝ}
    (e : Visit r U i a A η) (p : 0 ≤ η) (j : a' ≤ a) (k : A ≤ A') :
    Visit r U i a' A' η :=
  fun _ q => Icc_subset_Icc (mul_le_mul_of_nonneg_right j p)
    (mul_le_mul_of_nonneg_right k p) (e _ q)

theorem local_uniform (j : Local U (gas b W Λ)) (m : Skin.Linear U)
    (c₀ : Charged.Controlled d L hi) (h : Chamber d L hi)
    (cover : Covers b y) (f : L ≤ F) (mw : MeasurableSet W) (k : 0 ≤ K) :
    ∃ a > (0:ℝ), ∃ A > (0:ℝ), ∃ H > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η ≤ α i) →
    ∀ (r : Physical d L hi α K) (i : Fin 4), α i.castSucc.castSucc = 1 / η ^ 2 →
      Visit r U i a A η := by
  choose a pa H ph lower using fun i => j.lower_visits c₀ h cover f mw i k
  choose A pA bound using fun i => upper (hi := hi) d h.room.le k i m
  obtain ⟨C,g⟩ := Finite.exists_le H
  obtain ⟨B,w⟩ := Finite.exists_le A
  obtain ⟨i₀,_,z⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  refine ⟨a i₀,pa _, B,(pA 0).trans_le (w _),C,(ph 0).trans_le (g _),?_⟩
  filter_upwards [eventually_all.mpr lower,eventually_mem_nhdsWithin] with η l p
  change 0 < η at p
  intro α e n r i u Q q
  have fe := l i α e (fun s j => (div_le_div_of_nonneg_right (g i) p.le).trans (n s j))
    u r (regular b.R Λ) (q i) (q 2)
  have le := bound i _ p r u.ge (regular b.R Λ) (q i) (q 2)
  exact ⟨(mul_le_mul_of_nonneg_right (z _ (Finset.mem_univ i)) p.le).trans fe,
    le.trans (mul_le_mul_of_nonneg_right (w i) p.le)⟩

end Shift

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
