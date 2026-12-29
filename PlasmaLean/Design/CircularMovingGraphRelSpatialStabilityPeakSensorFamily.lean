/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSensorExact

/-! # Intrinsic control together with fixed-aperture witnesses -/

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


namespace Device

variable {τ b c ε : ℝ} (d : Device τ b)


open Conduction Conduction.PlanarResponse.Opening

open Stability.Peak


theorem RateWitnesses.restrict {d : Device τ b} {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {θ width ξ γ Λ minD e b' z f η σ σ' X A : ℝ} {α : Fin 6 → ℝ}
    {P : Parameters} {P₀ R N Q L : ℝ} {s : Sensors}
    (h : d.RateWitnesses x y ε θ width ξ γ α P P₀ R N Q L s Λ minD e b' z f η σ X A)
    (le : σ' ≤ σ) :
    d.RateWitnesses x y ε θ width ξ γ α P P₀ R N Q L s Λ minD e b' z f η σ' X A := by
  obtain ⟨pl,gt,C,B,i,j,E₀,B₀,Z,F,hc,hq,ql,eq,a,b,z,f,p,marks,B',lo,hi,q,w,u₀,
    init,unchanged,changed,run⟩ := h
  exact ⟨pl,gt,C,B,i,j,E₀,B₀,Z,F,hc,hq,ql,eq,a,b,z,f,p,marks,B',lo,hi,q,w,u₀,
    init,unchanged,fun _ k => changed _ (Ioc_subset_Ioc_right le k),
    fun lim => run (Icc_subset_Icc_right le lim)⟩

end Device

open Conduction
open Rel.Kernel.Local.Reaction (commonParameters)

namespace Stability.Peak

variable {τ b C ε width ξ γ P₀ N X A : ℝ}
    {dev : Device τ b} {pc : 0 ≤ C} {common : KineticFamily dev.a pc P₀ N}

/-- One accuracy class and scale threshold cover existence for every
physical aperture and all current and physical measurements on every
metered run, including runs using other sensors. -/
def UncutReadings (dev : Device τ b) (ε width ξ γ : ℝ) (pc : 0 ≤ C)
    (P₀ N X A : ℝ) (common : KineticFamily dev.a pc P₀ N) : Prop :=
  ∃ R > 0, ∀ M₀ : ℝ, ∀ᶠ L : ℝ in atTop, P₀ < L ∧
    ∀ {c : ℝ} (x : Zone dev.a c 1) (y : Zone dev.a c 0.9),
    let P := commonParameters x.fit pc
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, α i ≤ M₀) →
    Sections.IntrinsicControl dev x y ε width ξ γ P P₀ R N P₀ L α X ∧
    ∀ θ, Stability.Fits dev.v θ → ∀ minD e b' z f η : ℝ,
      0 < e → 0 < b' → 0 < z → 0 < f → 0 < η →
      ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop,
      (∀ D ≥ A, ∀ hd : Collision.A+7000 ≤ D,
        dev.RateWitnesses x y ε θ width ξ γ α P P₀ R N P₀ L
          (Sensors.radial _ (common x y).radial D hd) Λ minD e b' z f η σ X A) ∧
      ∀ amp ∈ Icc (0:ℝ) σ, ∀ {K : ℝ} {s : Sensors}
        (m : MeteredRun dev.v dev.H x y ε P P₀ R N P₀ L s (fun i v => α i/v^3) dev.W K Λ amp),
        Sections.RateReadings m width ξ γ X ∧ Sections.PhysicalReadout m X (common x y).radial

theorem CommonApertures.uncut
    (h : CommonApertures dev ε width ξ γ pc P₀ N X A common) :
    UncutReadings dev ε width ξ γ pc P₀ N X A common := by
  obtain ⟨R,p,r⟩ := h
  refine ⟨R,p,fun M₀ => ?_⟩
  filter_upwards [r M₀] with L q
  refine ⟨q.1,?_⟩
  intro c x y P α pos ceil
  obtain ⟨k,g⟩ := q.2 x y α pos ceil
  have l := (k (max L (Collision.A+7000)) (le_max_left ..) (le_max_right ..)).intrinsic
    (common x y) q.1 (le_max_left ..)
  refine ⟨l,?_⟩
  intro θ fit minD e b' z f η pe pb pz pf pη
  obtain ⟨σ,pσ,u⟩ := g θ fit minD e b' z f η pe pb pz pf pη
  obtain ⟨δ,pδ,v⟩ := l
  refine ⟨min σ δ,⟨lt_min pσ.1 pδ,(min_le_left ..).trans pσ.2⟩,?_⟩
  filter_upwards [u,v] with Λ witness all
  refine ⟨fun D wide hd => (witness D wide hd).restrict (min_le_left ..),?_⟩
  intro amp sm K s m
  have read := all amp (Icc_subset_Icc_right (min_le_right ..) sm) m
  exact ⟨read,read.exact _⟩

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
