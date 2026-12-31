/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronShell

/-! # Removing the auxiliary spectral window in regional observations -/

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

theorem slot (r : Physical d L hi α K) (s : ℝ) (z : Space) :
    ∀ᵐ p, 0 ≤ rawLaw v.a.p b.P (r.cells s z) (5,p) ∧
      (p ∉ band → rawLaw v.a.p b.P (r.cells s z) (5,p) = 0) := by
  have h : Packed b.P (b.P.A+10*b.N) L (r.cells s z) :=
    ⟨b.box,r.traces.box _ _,r.traces.fuel _ _,r.traces.support _ _⟩
  exact (neutron_slot h v.a.p).mono fun _ h => ⟨h.1,h.2.1⟩

theorem actual_band (r : Physical d L hi α K) (A : Set Space)
    (o : Bool) (q : Space → ℝ) (t : ℝ) :
    actual r A (band.indicator q) o t = actual r A q o t := by
  apply integral_congr_ae
  filter_upwards with s
  apply integral_congr_ae
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards [slot r s z] with p g
  by_cases a : p ∈ band
  · rw [indicator_of_mem a]
  rw [g.2 a,zero_mul,zero_mul]

theorem emitted_band (r : Physical d L hi α K) (A : Set Space)
    (q : Space → ℝ) (t : ℝ) :
    emitted r A (band.indicator q) t = emitted r A q t := by
  apply integral_congr_ae
  filter_upwards with s
  apply integral_congr_ae
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards [slot r s z] with p g
  by_cases a : p ∈ band
  · rw [indicator_of_mem a]
  rw [g.2 a,zero_mul,zero_mul]

theorem inventory_band (r : Physical d L hi α K) (n : ∀ i, 0 ≤ α i) (m : α 5 = 0)
    (src : ∀ s ∈ Icc (0:ℝ) 10, Charged.SourceAt v.a.p b.P (r.cells s) (Z s))
    (p : t ∈ Icc (0:ℝ) 10) (i : IntegrableOn Z (Ioc 0 t))
    (A : Set Space) (q : Space → ℝ) :
    inventory r A (band.indicator q) t = inventory r A q t := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (cloud_actual r n m p i src),
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod (cloud_band r src p i))] with z e g
  apply integral_congr_ae
  filter_upwards [e,g] with w h l
  by_cases a : w ∈ band
  · rw [indicator_of_mem a]
  rw [← h,l a,zero_mul,zero_mul]

theorem tally_band (h : Chamber d L hi) (y : Isotropic d L hi Y)
    (f : Charged.RadialHistory b Y V) (p : t ∈ Icc (0:ℝ) 10)
    (A : Set Space) (o : Bool) (q : Space → ℝ) :
    tally A (band.indicator q) o t V = tally A q o t V := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s i
  have w : s ∈ Icc (0:ℝ) 10 := ⟨i.1.le,i.2.trans p.2⟩
  obtain ⟨X,e,g⟩ := Charged.population_radial h y w
  obtain ⟨U,j,k⟩ := f.2.2 s w
  have l : U = X := Lp.ext (j.trans e.symm)
  subst U
  have v : ∀ᵐ z, z.2 ∉ band → neutron (V s) z = 0 := by
    have a : MeasurableSet {z | z.2 ∉ band → neutron (V s) z = 0} := by
      simp only [imp_iff_not_or,not_not,ofPred_or]
      exact (measurable_snd band_meas).union
        (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable measurable_const)
    refine (Measure.ae_prod_iff_ae_ae a).mpr ?_
    filter_upwards [Measure.ae_ae_of_ae_prod (neutron_ae (V s)),k,g.pack] with z o l i
    filter_upwards [o,species_ae l (5:Fin 6),neutron_slot i v.a.p] with u e q i
    exact fun a => e.trans (q.trans (i.2.1 a))
  apply integral_congr_ae
  filter_upwards [v] with z m
  by_cases j : z.2 ∈ band
  · rw [indicator_of_mem j]
  rw [m j,zero_mul,zero_mul]

theorem count_source (r : Physical d L hi α K) (A : Set Space) (t : ℝ) :
    emitted r A (fun _ => 1) t =
      ∫ s in Ioc (0:ℝ) t, ∫ z in A, Operation.events v.a.p b.P (r.cells s z) := by
  apply integral_congr_ae
  filter_upwards with s
  apply integral_congr_ae
  filter_upwards with z
  have h : Packed b.P (b.P.A+10*b.N) L (r.cells s z) :=
    ⟨b.box,r.traces.box _ _,r.traces.fuel _ _,r.traces.support _ _⟩
  simp only [mul_one]
  exact (Operation.counts (b:=v.a.p) h).2.2.2.2.2

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
