/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnarStock

/-! # A common cap and a common exceptional set for the measured inventory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening
open Conduction.Transit

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}



variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    {J : Set Space} {B : ℝ × ℝ → Space}


def alignedStock (k : ℕ) :=
  localStock L (fun i => aligned (fun n => (r.run.run n).time)
    r.run.Y (fun _ => 0) r.run.z i k)

def stockCeiling (s : Sensors) (L : ℝ) :=
  ∑ i, (‖carrierWeight i‖ * s.v.M) * volume.real (closedBall (0:Space) L)

theorem stock_observation (ten : T < 10) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space,
      (∀ k, ‖alignedStock r k (WithLp.toLp 2 (t,x))‖ ≤ stockCeiling s L) ∧
      Tendsto (fun k => alignedStock r k (WithLp.toLp 2 (t,x))) atTop
        (𝓝 (carriers (r.cells t x))) := by
  let u := r.run.sample.observations
  have m : MeasurableSet (Pulse.slab 10) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst 2 ℝ Space).measurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ten.le) le_rfl) r.traces.slices,
    patch_ae m u.limit T,patch_ae m (ae_all_iff.mpr (fun k => u.seq k)) T,
    patch_ae m (ae_all_iff.mpr u.moments) T] with t ht tr l a b
  filter_upwards [tr,l,a,b] with x g y w h
  have j : WithLp.toLp 2 (t,x) ∈ Pulse.slab 10 := ⟨ht.1,ht.2.trans_lt ten⟩
  refine ⟨fun k => stock_cap (w j k),?_⟩
  rw [g,Transport.stateAt,← stock_eq (Y := r.run.g) (y j)]
  exact tendsto_finsetSum Finset.univ fun i _ => h j i _ continuous_const

theorem stock_version (ten : T < 10) (p : Space) :
    ∀ᶠ k in atTop, amount T L J p ((r.run.run (r.run.z k)).f) =
      ∫ t in Ioc 0 T, ∫ x in J, alignedStock r k (WithLp.toLp 2 (t,x+p)) := by
  filter_upwards [r.run.sample.mono.tendsto_atTop.eventually r.run.full] with k hk
  refine integral_congr_ae ?_
  filter_upwards [stock_represents r.run.sample (n:=k) (ten.trans_eq hk.symm)] with t h
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae ((measurePreserving_add_right volume p).quasiMeasurePreserving.ae h)]
    with x hx
  simp only [add_zero] at hx
  rw [← hx]
  unfold densityOf alignedStock localStock
  apply Finset.sum_congr rfl
  intro i _
  exact integral_congr_ae (ae_of_all _ (fun y => mul_comm _ _))
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
