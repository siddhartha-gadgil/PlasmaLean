/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarReading

/-! # The paired nonlinear reading at every poloidal and toroidal angle -/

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


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
variable {r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
      (Sensors.radial _ d₀ F hi) angle W (budget n) (scale n) (amp n)}

variable {X Y : Space}

/-- The integral of this paired local probe over a poloidal parameter
uses precisely the arc length of each corrected poloidal curve. -/
def meterPair (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol) (T : ℝ) (q : AnglePoint) (t : ℝ) :=
  ‖poloidal w.Ψ w.i q‖ * meterProbe r T w.Ψ w.i q t +
    ‖poloidal w.Ψ w.o q‖ * meterProbe r T w.Ψ w.o q t

theorem meterPair_meas (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol) (T : ℝ) :
    Measurable (Function.uncurry (meterPair r T)) := by
  have a := device_inner w
  have b := device_outer w
  exact ((a.speed.norm.measurable.comp measurable_fst).mul
    (meterProbe_meas r a T)).add ((b.speed.norm.measurable.comp measurable_fst).mul
    (meterProbe_meas r b T))

theorem face_components {f : Space → Space} (a : PhysicalFace Ψ j)
    (p : ‖f (movedPoint Ψ j q)‖ ≤ D) : ‖components Ψ j f q‖ ≤ D := by
  obtain ⟨O,h⟩ := a.rotation q
  change ‖axes Ψ j q (f _)‖ ≤ D
  rw [h,O.norm_map]
  exact p

theorem Growing.readings (ex : Growing r α M P) (short : T ∈ Ioo (0:ℝ) 10)
    (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L) :
    ∃ K ≥ (0:ℝ), ∀ q, ∃ g : ℝ → ℝ,
      Reading T (‖poloidal w.Ψ w.i q‖*K+‖poloidal w.Ψ w.o q‖*K)
        (coefficient w x y (chargeUnit ε) q) (fun n => meterPair (r n) T q) g := by
  have ten := short.2.le
  have cap := (SheetRun.cap_le short.1 ten bd.positive).trans large
  obtain ⟨C₀,pc,run⟩ := uniform_realization w.a.p par short.1 ex.shared.start ex.settings.bp
    ex.shared.reach (chargeUnit ε) D (by norm_num : (0:ℝ) ≤ 22) ex.power
  have source : Pulse.Sample.Singular L angle :=
    (SheetRun.cube_rates ex.power ex.law L).2.2
  obtain ⟨K,pK,bound⟩ := drive_bound w.a.p par (chargeUnit ε) M P D T pc source
  refine ⟨K,pK,?_⟩
  intro q
  obtain ⟨a,b,c,d⟩ := PlanarResponse.tangential w q
  have i := incident a b (face_components (device_inner w) (bd.core q))
    (face_components (device_inner w) (bd.inside q))
  have o := incident c d (face_components (device_outer w) (bd.outside q))
    (face_components (device_outer w) (bd.vacuum q))
  have h := ex.shared.inner.fits (inventory x) (chargeUnit ε)
  have k := ex.shared.outer.fits (inventory y) (chargeUnit ε)
  have f := fits_vacuum (charges (chargeUnit ε)) ex.shared.start.le P
  have law : ∀ i, ∃ l : ℝ, 0 ≤ l ∧ ∀ t, 0 < t → angle i t = l/t^3 :=
    fun i => ⟨α i,ex.power i,fun _ _ => by rw [ex.law]⟩
  rw [← ex.law] at run
  obtain ⟨u,pu⟩ := run cap h k i
  obtain ⟨v,pv⟩ := run cap k f o
  obtain ⟨a₀,b₀⟩ := prefix_untouched u v ex.shared ex.settings.hc ex.settings.hq
    le_rfl ex.settings.hl ten
  have length : 2*T+2 ≤ 22 := by linarith
  have cx := plasma_launch ex.shared.inner ex.settings.hl (chargeUnit ε)
  have cy := plasma_launch ex.shared.outer ex.settings.hl (chargeUnit ε)
  have cv := vacuum_launch (chargeUnit ε) L
  have g := single_reading (fun n => meterProbe_integrable (r n) (device_inner w) T q)
    u cx cy a₀ ten (by norm_num) law (bound u pu.le) (ex.inner_probe short length u)
  have j := single_reading (fun n => meterProbe_integrable (r n) (device_outer w) T q)
    v cy cv b₀ ten (by norm_num) law (bound v pv.le) (ex.outer_probe short length v)
  have zero (X Y) : seedImpulse (vacuumSeed (charges (chargeUnit ε))) false X Y 1 = 0 := by
    simp [seedImpulse,vacuumSeed]
  rw [zero,add_zero] at j
  exact ⟨_,g.pair j (norm_nonneg _) (norm_nonneg _)⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
