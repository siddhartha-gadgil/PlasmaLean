/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutInventorySmall
public import PlasmaLean.Design.CircularMovingGraphCutTube
public import PlasmaLean.Design.CircularMovingGraphBurnRetainSpatialTransfer

/-! # From spatial readouts to retained-ash inventory and power margins -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts

open Burn.Operating Bath.Burn Bath.Burn.Retain
variable {A O W B E : Set Space} {c C M L : ℝ} {U : ℝ → Set Space}

variable {T : ℝ} {hT : T ∈ Icc 15 15.01} {x : Retain.Layer T hT 0.01}
  {y : Retain.Layer T hT 0.009} {bad : Set Space} {h : PulseHistory 10}

/-- Measured density integrals. Energy and the two physical rates are
in SI units. At any time all cuts use the same function of position. -/
structure InventoryData (x : Retain.Layer T hT 0.01) (y : Retain.Layer T hT 0.009)
    (M : ℝ) (A O E bad : Set Space) (U : ℝ → Set Space) (h : PulseHistory 10) : Prop where
  heat : ∀ t ∈ Retain.I, ∃ f, CellDensity A O E bad
    (Fusion.keV*(x.x t).thermal) (Fusion.keV*(y.x t).thermal) M f ∧
    ∀ r ∈ Ioc (0:ℝ) 1, (h.volume r).energy t = ∫ z in U r, f z
  particles : ∀ t ∈ Retain.I, ∀ i, ∃ f, CellDensity A O E bad (x.count i t) (y.count i t) M f ∧
    ∀ r ∈ Ioc (0:ℝ) 1, ((h.volume r).species i).inventory t = ∫ z in U r, f z
  fusion : ∀ t ∈ Retain.I, ∃ f, CellDensity A O E bad
    (Fusion.keV*x.release.rate t) (Fusion.keV*y.release.rate t) M f ∧
    ∀ r ∈ Ioc (0:ℝ) 1, (h.volume r).fusion.rate t = ∫ z in U r, f z
  dep : ∀ t ∈ Retain.I, ∃ f, CellDensity A O E bad
    (Fusion.keV*x.dep.rate t) (Fusion.keV*y.dep.rate t) M f ∧
    ∀ r ∈ Ioc (0:ℝ) 1, (h.volume r).alphaDep.rate t = ∫ z in U r, f z

theorem inventory_errors (n : Nested A O E B U)
    (s : SmallLayer n bad M (0.0003*Fusion.keV)) (mb : MeasurableSet bad)
    (p : ProfileMargins n.geometry x y h) (d : InventoryData x y M A O E bad U h) :
    SpatialErrors n.geometry x y (occupied O E) h := by
  refine ⟨n.occupied_mem,?_,?_,p.density,p.core,p.edge,?_,?_⟩
  · intro r hr t ht
    obtain ⟨f,u,v⟩ := d.heat t ht
    have z := (abs_le.mp ((u.count_error n mb (Ioc_subset_Icc_self hr)).trans (s.count r hr))).1
    rw [v r hr]
    simp only [Retain.region]
    linarith only [z,mul_pos joule (design_count_pos n.geometry hr)]
  · intro r hr t ht i
    obtain ⟨f,u,v⟩ := d.particles t ht i
    have z := (abs_le.mp ((u.count_error n mb (Ioc_subset_Icc_self hr)).trans (s.count r hr))).1
    rw [v r hr]
    simp only [Retain.species]
    unfold Fusion.keV at z
    linarith only [z,design_count_pos n.geometry hr]
  · intro t ht
    obtain ⟨f,u,v⟩ := d.fusion t ht
    have z := (abs_le.mp ((u.power_error n mb).trans s.power)).1
    have eq := v 1 Retain.full_cut
    rw [n.last] at eq
    simp only [Retain.region,power,pair,PulseHistory.fusion]
    linarith only [z,eq,mul_pos joule (design_count_pos n.geometry
      ⟨n.geometry.inner.trans n.occupied_mem.1,n.occupied_mem.2⟩)]
  · intro t ht
    obtain ⟨f,u,v⟩ := d.dep t ht
    have z := (abs_le.mp ((u.power_error n mb).trans s.power)).2
    rw [v 1 Retain.full_cut,n.last]
    simp only [Retain.region,power,pair]
    linarith only [z]

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
