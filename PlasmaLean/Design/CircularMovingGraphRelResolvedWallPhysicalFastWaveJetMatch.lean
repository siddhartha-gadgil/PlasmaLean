/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetPlan

/-! # Physical source approximation on a fast observation interval -/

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
  (G : ℝ → PhaseHilbert)

/-- The moving density may be replaced by an admissible nearby density
for estimating the reaction source. The frozen Lorentz operator still
acts on the full angular profile. -/
def Match (α : Fin 6 → ℝ) (y t η B : ℝ) : Prop :=
  ∃ V : Species.Total, MemLp (⇑V) 2 Species.ν ∧ Truncated L V ∧
    Angular.Bound (moving d₀ α t - ⇑V) η ∧
    ∀ {K} (r : Physical d₀ L hi α K) (n : ℕ) (s : ℝ),
    Angular.Bound (collision (r.evolution.run n).source s V -
      transport d₀ (moving d₀ α t) - ⇑(G (y*t))) B

/-- A bounded source discrepancy is also permitted in an unresolved
initial interval, provided the area of this discrepancy is small. -/
def SourceLayer (T η y : ℝ) (α : Fin 6 → ℝ) : Prop :=
  ∃ A ≥ (0:ℝ), ∃ σ ≥ (0:ℝ), σ*A ≤ η ∧
    (∀ t > (0:ℝ), y*t ≤ T → Match d₀ L hi G α y t η (η+A)) ∧
    ∀ t > (0:ℝ), y*t ∈ Icc σ T → Match d₀ L hi G α y t η η

variable {L hi G} {y : ℝ}

theorem estimate (h : Exposure.Profile X) (k : Budget b L hi K) (p : 0 ≤ K)
    (m : ∀ i, 0 ≤ α i) (q : 0 < y) (pt : t ∈ Ioc (0:ℝ) 1) (g : 0 < γ)
    (l : y*(t+γ) ≤ T) {K' : ℝ} {d : Physical d₀ L hi α K'} {n : ℕ}
    (a : Prepared d₀ G X T η γ t y d n) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t)
    {B : ℝ} (ha : Match d₀ L hi G α y (s+γ) η B) :
    let f := d.evolution.run n
    let Z := Angular.size (Angular.discrepancy f.f (witness d₀ α y X γ) s)
    Angular.Bound (Angular.defect f.source (Mixed.clock α) masses (electricField d n)
      (magneticField d n) (d.evolution.ε n) f.f (witness d₀ α y X γ) s)
      ((2*K+5)*η + B + K*Z) := by
  intro f Z
  have v : y*(s+γ) ∈ Icc (0:ℝ) T :=
    ⟨mul_nonneg q.le (add_nonneg hs.1.le g.le),
      (mul_le_mul_of_nonneg_left (add_le_add_left hs.2.le γ) q.le).trans l⟩
  have u : s ∈ Ioo (0:ℝ) 1 := Ioo_subset_Ioo_right pt.2 hs
  have r : s ∈ Icc (0:ℝ) 10 := Icc_subset_Icc_right (by norm_num)
    (Ioo_subset_Icc_self u)
  have z := f.full.evolution.box s r
  obtain ⟨c,j⟩ := a.phase s hs _ v
  obtain ⟨V,mem,tr,w,v₁⟩ := ha
  let C := collision f.source s V
  have J : Angular.Bound (collision f.source s (f.f s) - C) (K*Z + 2*K*η) := by
    unfold C Z
    rw [Angular.discrepancy,witness_eval _ g (Ioo_subset_Icc_self u),corrected]
    exact Angular.Cost.feedback k p _ (Sample.initial_square z) mem
      (a.trunc s (Ioo_subset_Icc_self u)) tr EventuallyEq.rfl w c
  have A := (v₁ d n s).add (a.jump _ v)
  rw [← add_assoc,sub_add_sub_cancel] at A
  have r₀ := ((((J.add A).add (a.orbit s hs)).sub (a.magnetic s hs)).sub j)
  rw [witness_defect d₀ m h g q u _ _ _ _ C (transport d₀ (moving d₀ α (s+γ)))]
  unfold Z f
  convert r₀ using 1
  · unfold driftAt
    abel
  ring
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
