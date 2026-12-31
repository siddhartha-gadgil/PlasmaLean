/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveTaylor
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveSaturation

/-! # One approximation from the initial layer to the outgoing free wave -/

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

/-- Natural size of the self-field change, quadratic at launch and
linear after appreciable exposure. -/
def scaleTime (α : Fin 6 → ℝ) (t : ℝ) := t * min 1 ((α 0+α 2)*t)

theorem scaleTime_nonneg (hp : ∀ i, 0 ≤ α i) (p : 0 ≤ t) :
    0 ≤ scaleTime α t :=
  mul_nonneg p (le_min zero_le_one (mul_nonneg (add_nonneg (hp 0) (hp 2)) p))

def actual (r : Physical d L hi α K) (t : ℝ) :=
  forced (field v d.width d.length) (fun s => -r.evolution.J s) t

/-- The full state, with the linear overlap of the two regimes removed.
Only rates 0 and 2 enter this expression. -/
def composite (d : Loaded b W S w Λ) (α : Fin 6 → ℝ) (t : ℝ) :=
  freeState d t + t • (Relaxation.profile d.profile.data (α 0*t) (α 2*t) - entry d)

theorem overlap (r : Physical d L hi α K) (p : 0 < t) :
    ‖actual r t - composite d α t‖ ≤
      t * ‖velocity r t - Relaxation.profile d.profile.data (α 0*t) (α 2*t)‖ +
      ‖freeState d t - field v d.width d.length - t • entry d‖ := by
  have i : actual r t - composite d α t =
      t • (velocity r t - Relaxation.profile d.profile.data (α 0*t) (α 2*t)) -
      (freeState d t - field v d.width d.length - t • entry d) := by
    rw [smul_sub,velocity,smul_inv_smul₀ p.ne',composite,smul_sub,actual]
    abel
  rw [i]
  exact (norm_sub_le ..).trans_eq (by rw [norm_smul,Real.norm_of_nonneg p.le])

theorem nearby (d : Loaded b W S w Λ) (h : b.Q ≤ L)
    (hi : Rel.Collision.A + 7000 ≤ F) (p : 0 < η) :
    ∃ N > (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      N ≤ α 0+α 2 → ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Ioc (0:ℝ) σ,
        ‖actual r t - composite d α t‖ ≤ η * scaleTime α t := by
  obtain ⟨C,q,k⟩ := quadratic d
  obtain ⟨N,n,T,m,j⟩ := relative_profile d h hi (half_pos p)
  refine ⟨max N (C/(η/2)),lt_max_of_lt_left n,min T ((η/2)/C),
    ⟨lt_min m.1 (by positivity),(min_le_left ..).trans m.2⟩,?_⟩
  intro α a r K y t i
  have z := j α a ((le_max_left ..).trans r) y t
    (Ioc_subset_Ioc_right (min_le_left ..) i)
  have l : C*t ≤ η/2 * min 1 ((α 0+α 2)*t) := by
    rw [mul_min_of_nonneg _ _ (half_pos p).le,mul_one,← mul_assoc]
    exact le_min (by rw [mul_comm];exact (le_div_iff₀ q).mp (i.2.trans (min_le_right ..)))
      (mul_le_mul_of_nonneg_right ((div_le_iff₀' (half_pos p)).mp
        ((le_max_right ..).trans r)) i.1.le)
  refine (overlap y i.1).trans ((add_le_add
    (mul_le_mul_of_nonneg_left z i.1.le)
    ((k t i.1.le).trans (mul_le_mul_of_nonneg_right l i.1.le))).trans_eq ?_)
  unfold scaleTime
  ring

theorem late (h : Chamber d L hi) (p : 0 < η) (q : 0 < s) :
    ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ {K} (r : Physical d L hi α K),
      ∀ t ∈ Icc s (10:ℝ), ‖actual r t - composite d α t‖ ≤ η * scaleTime α t := by
  filter_upwards [settle d q (half_pos p),all_time h (mul_pos q (half_pos p))]
    with α b c K r t i
  obtain ⟨z,k⟩ := b t i.1
  have m := (q.le.trans i.1)
  have y : ‖actual r t - freeState d t‖ ≤ s*(η/2) := c r t ⟨m,i.2⟩
  rw [composite,← sub_sub,scaleTime,z,mul_one]
  refine (norm_sub_le ..).trans ((add_le_add (y.trans
    (mul_le_mul_of_nonneg_right i.1 (half_pos p).le)) ?_).trans_eq
    (show t*(η/2)+t*(η/2)=η*t by ring))
  rw [norm_smul,Real.norm_of_nonneg m]
  exact mul_le_mul_of_nonneg_left k m

/-- Uniform error on the scale t·min(1,(α₀+α₂)t), including arbitrarily
small times, the transition layer, and the entire ten-second pulse.
No ratios between the diverging rates are prescribed. -/
theorem matched (h : Chamber d L hi) (p : 0 < η) :
    ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ {K} (r : Physical d L hi α K),
      ∀ t ∈ Icc (0:ℝ) 10, ‖actual r t - composite d α t‖ ≤ η * scaleTime α t := by
  obtain ⟨N,n,σ,j,g⟩ := nearby d h.room.le hi p
  filter_upwards [eventually_ge_atTop (fun _ : Fin 6 => N),late h p j.1] with α a k K r t i
  rcases i.1.eq_or_lt with e|e
  · rw [← e]
    simp [actual,composite,scaleTime,forced,interaction,freeState]
  rcases le_total t σ with l|l
  · have b : ∀ i, 0 ≤ α i := fun i => n.le.trans (a i)
    exact g α b ((show N ≤ α 0 from a 0).trans
      (le_add_of_nonneg_right (b 2))) r t ⟨e,l⟩
  exact k r t ⟨l,i.2⟩

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
