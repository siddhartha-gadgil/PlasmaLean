/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupBarrier

/-! # Exponential comparison along the exact relativistic particle paths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

namespace Supremum

open Rel.Kernel Rel.Kernel.Local

variable {x₀ : Total} {T ρ P M N R J δ l B : ℝ}
    {G : ℝ → Cell → Cell} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {D H : Flight.Field} {a : Mild.Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {χ : Pulse.Weight} {Y : Pulse.Exterior.Profile} {V : ℝ → Cell}
    {b : Space} {t : ℝ} {f g : ℝ → Total}

theorem flight_bound {s : ℝ} (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)
    (D H : Flight.Field) (l : s ≤ t) {w : Total}
    (j : LocalBound (ball b (J-s)) B w) :
    LocalBound (ball b (J-t)) B (Species.transport m q pm D H 1 s t w) := by
  filter_upwards [Species.transport_ae m q pm D H 1 s t w,
    (Species.preserves m q pm D H t s).quasiMeasurePreserving.ae j] with z i k hz
  rw [i]
  apply k
  have e : dist (Species.run m q pm D H t s z).1 z.1 ≤ t-s := by
    rw [dist_eq_norm]
    simpa only [Species.run,abs_sub_comm s t,abs_of_nonneg (sub_nonneg.mpr l)] using
      Flight.light (q z.2.1) D H (pm z.2.1) t s (z.1,z.2.2)
  exact mem_ball.mpr ((dist_triangle _ z.1 _).trans_lt
    (by linarith only [mem_ball.mp hz,e]))

theorem flight_compare
    (c : Continuous f) (m₀ : Continuous g)
    (p : 0 ≤ T)
    (y : ∀ t ∈ Ioo (0:ℝ) T,
      HasDerivAt (fun s => Species.transport m q pm D H 1 s 0 (f s))
        (Species.transport m q pm D H 1 t 0 (g t-ρ • f t)) t)
    (j : LocalBound (ball b J) B (f 0))
    (k : ∀ t ∈ Ioo (0:ℝ) T, LocalBound (ball b (J-t)) ((ρ+l)*(B*Real.exp (l*t))) (g t)) :
    LocalBound (ball b (J-T)) (B*Real.exp (l*T)) (f T) := by
  let U := Species.transport m q pm D H 1
  have r : Streaming U := Species.streaming m q pm D H
  have z : ∀ t ∈ Ioo (0:ℝ) T,
      HasDerivAt (fun s => U s T (f s)) (U t T (g t)-ρ • U t T (f t)) t := by
    intro t ht
    have h := ((U 0 T).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t (y t ht)
    change HasDerivAt (fun s => U 0 T (U s 0 (f s))) (U 0 T (U t 0 (g t-ρ • f t))) t at h
    simp only [r.chain,map_sub,map_smul] at h
    exact h
  have w (g : ℝ → Total) (cg : Continuous g) : Continuous (fun s => U s T (g s)) :=
    r.joint.comp (continuous_id.prodMk (continuous_const.prodMk cg))
  have init := flight_bound (s:=0) m q pm D H p (J:=J) (by simpa using j)
  have v := comparison p (w _ c) (w _ m₀) z init
    (fun t ht => flight_bound m q pm D H ht.2.le (k t ht))
  rw [r.unit] at v
  exact v

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
