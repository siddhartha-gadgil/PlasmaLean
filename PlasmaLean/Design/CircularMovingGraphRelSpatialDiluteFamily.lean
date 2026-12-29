/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteObserved
public import PlasmaLean.Design.CircularMovingGraphRelSpatialTenSeconds

/-! # Lower density and longer finite duration at any protected magnetic ceiling -/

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
namespace Dilute


open Conduction Fields.QSRank
variable {τ b : ℝ} (d : Device τ b)

/-- The geometry and the preparation precede the choice of the upper
bound on the measured field. The six rate thresholds can depend on
the dilution, the reading width and the relative accuracy. -/
def Family (ρ Bmax : ℝ) : Prop :=
  ∀ c ∈ Icc (52000:ℝ) 52002,
  ∃ x : Zone d.a c 1, ∃ y : Zone d.a c 0.9, Homogeneous x ∧ Homogeneous y ∧
    Reacting x y pulsePermeability d.v d.H ∧
    ∀ᶠ a : ℝ in atTop, 1 ≤ a ∧
      LaunchJumps x y (Gyro.epsVac/a^2) d.v d.H ∧
      ∃ H : ℝ, 0 < H ∧ ∀ h ∈ Ioc (0:ℝ) H, ∀ δ : ℝ, 0 < δ →
      ∃ A : Fin 6 → ℝ, (∀ i, 0 < A i) ∧
      ∀ α : Fin 6 → ℝ, (∀ i, A i ≤ α i) →
      ∀ draw : ℝ≥0, ∀ minD e m z f : ℝ, 0 < e → 0 < m → 0 < z → 0 < f →
        Observed d a ρ Bmax H h δ x y d.markedCuts α draw minD e m z f

theorem family {ρ F Bmax : ℝ} (bnd : ∀ᶠ Λ in atTop, d.Bands ρ Λ F)
    (pos : 0 < Bmax) : Family d ρ Bmax := by
  intro c hc
  obtain ⟨x,y,hx,hy,r,h⟩ := d.ten_seconds.2 c hc
  refine ⟨x,y,hx,hy,r,?_⟩
  have small : ∀ᶠ a : ℝ in atTop, Real.sqrt (Conduction.peak d Gyro.epsVac ρ) / a < Bmax :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds pos)
  filter_upwards [d.eventually_dilute ρ,small] with a u v
  have he := div_pos Gyro.eps_pos (sq_pos_of_pos (zero_lt_one.trans_le u.1))
  obtain ⟨j,op,_⟩ := h _ he
  refine ⟨u.1,j,observe d op u.1 v ?_⟩
  filter_upwards [bnd,u.2] with Λ b k
  exact k _ b

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
