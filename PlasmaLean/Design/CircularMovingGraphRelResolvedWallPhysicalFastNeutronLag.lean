/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronFinite
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronLamp

/-! # Uniform lag between births and first exit -/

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

namespace Ballistic
open Pulse.Sample MaxwellGroup
variable {φ : Point → ℝ} {t T K : ℝ} {Z V : ℝ → RelJump.Square}

namespace Passage
variable {A : Set Space} {q : Space → ℝ} {R : Cloud}

theorem delay (r : Physical d L hi α K)
    (src : ∀ s ∈ Icc (0:ℝ) 10, Charged.SourceAt v.a.p b.P (r.cells s) (Z s))
    (p : t ∈ Icc (0:ℝ) 10) (i : IntegrableOn Z (Ioc 0 t))
    (a : MeasurableSet A) (e : ⇑R =ᵐ[volume] screen A q) (j : ∀ p, 0 ≤ q p)
    {D : ℝ} (d₀ : 0 ≤ D) (b : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    actual r A q true t ∈ Icc (emitted r A q (t-6.454*D)) (emitted r A q t) := by
  have h := count_int (gate_cont a R true t) (gate_norm a e true t) i
  have x := count_int (G:=fun _ => R) continuous_const (fun _ => le_rfl) i
  have k (s : ℝ) (u : s ∈ Ioc 0 t) :=
    bounds r (src s ⟨u.1.le,u.2.trans p.2⟩) a e j t
  have q₀ : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) t),
      0 ≤ ⟪gate a R true t s,neutron (Z s)⟫ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s u => (k s u).1
  rw [← count_actual r a e true p src,← count_emitted r a e p src]
  constructor
  · have l : t-6.454*D ≤ t := by linarith
    by_cases q₁ : 0 ≤ t-6.454*D
    · rw [← count_emitted r a e ⟨q₁,l.trans p.2⟩ src,count,integral_Ioc_eq_integral_Ioo]
      have m : Ioo 0 (t-6.454*D) ⊆ Ioc 0 t := Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right l)
      refine Eq.trans_le (integral_congr_ae ?_) (setIntegral_mono_set h q₀ (Eventually.of_forall m))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s u
      exact (early r (src s ⟨u.1.le,(m u).2.trans p.2⟩) a e d₀ b u.2).symm
    rw [emitted,Ioc_eq_empty (not_lt.mpr (le_of_not_ge q₁)),setIntegral_empty]
    exact integral_nonneg_of_ae q₀
  exact integral_mono_ae h x
    ((ae_restrict_mem measurableSet_Ioc).mono fun s u => (k s u).2)

theorem release_formula (r : Physical d L hi α K) (n : ∀ i, 0 ≤ α i) (f : L ≤ F)
    (p : t ∈ Icc (0:ℝ) 10) (a : MeasurableSet A) (v : volume A ≠ ⊤)
    (c : Convex ℝ A) (j : Continuous q) (u : ∀ p ∈ band, 0 ≤ q p)
    {D : ℝ} (d₀ : 0 ≤ D) (b : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    exit r A q t ∈ Icc (emitted r A q (t-6.454*D)) (emitted r A q t) := by
  obtain ⟨Z,i,src⟩ := source_finite r n f
  have e := screen_mem a v (j.measurable.indicator band_meas) (band_mem j)
  have g (x : Space) : 0 ≤ band.indicator q x := by
    by_cases m : x ∈ band
    · rw [indicator_of_mem m]
      exact u x m
    rw [indicator_of_notMem m]
  have k := delay r src p (i.mono_set (Ioc_subset_Ioc_right p.2))
    a e.coeFn_toLp g d₀ b
  rw [actual_band,emitted_band,emitted_band] at k
  rw [exit_eq r c]
  exact k

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
