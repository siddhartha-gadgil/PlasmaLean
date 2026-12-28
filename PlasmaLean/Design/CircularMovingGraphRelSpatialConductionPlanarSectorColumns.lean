/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorTorus

/-! # Independently weighted readings on the two corrected faces -/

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


variable {ρ : ℝ} (p : SectorProfile ρ) (β γ : ℝ)


def sectorSpeed (Ψ : Space ≃ₜ Space) (j : CurvedFace) (q : AnglePoint) :=
  p.angular β q.2 * ‖poloidal Ψ j q‖

theorem sectorSpeed_nonneg (Ψ : Space ≃ₜ Space) (j : CurvedFace) (q : AnglePoint) :
    0 ≤ sectorSpeed p β Ψ j q := mul_nonneg (p.nonneg _) (norm_nonneg _)

theorem sectorSpeed_cont (a : PhysicalFace Ψ j) : Continuous (sectorSpeed p β Ψ j) :=
  ((p.angular_cont β).comp continuous_snd).mul a.speed.norm

theorem sectorSpeed_bound (a : PhysicalFace Ψ j) :
    ∃ B ≥ (0:ℝ), ∀ q ∈ angularBox, sectorSpeed p β Ψ j q ≤ B := by
  obtain ⟨C,k⟩ := angularBox_compact.exists_bound_of_continuousOn
    (sectorSpeed_cont p β a).continuousOn
  exact ⟨max C 0,le_max_right _ _,fun q h =>
    (le_abs_self _).trans ((k q h).trans (le_max_left _ _))⟩

def sectorPair (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    (R : ℝ) (q : AnglePoint) (t : ℝ) :=
  sectorSpeed p β w.Ψ w.i q * meterColumn r R w.Ψ w.i q t +
    sectorSpeed p γ w.Ψ w.o q * meterColumn r R w.Ψ w.o q t

theorem sectorPair_meas (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    (R : ℝ) : Measurable (Function.uncurry (sectorPair p β γ r R)) := by
  have a := device_inner w
  have b := device_outer w
  exact (((sectorSpeed_cont p β a).measurable.comp measurable_fst).mul
    (meterColumn_meas r a R)).add (((sectorSpeed_cont p γ b).measurable.comp measurable_fst).mul
    (meterColumn_meas r b R))

theorem Growing.weighted_columns (ex : Growing r α M P) (short : T ∈ Ioo (0:ℝ) 10)
    (radius : 11 ≤ R) (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L) :
    ∃ K ≥ (0:ℝ), ∀ q, ∃ g : ℝ → ℝ,
      Reading T (sectorSpeed p β w.Ψ w.i q*K+sectorSpeed p γ w.Ψ w.o q*K)
        (sectorCoefficient w x y p β γ (chargeUnit ε) q) (fun n => sectorPair p β γ (r n) R q) g := by
  have ten := short.2.le
  have cap := (SheetRun.cap_le short.1 ten bd.positive).trans large
  obtain ⟨C₀,pc,run⟩ := uniform_realization w.a.p par short.1 ex.shared.start ex.settings.bp
    ex.shared.reach (chargeUnit ε) D (by linarith : (0:ℝ) ≤ R+11) ex.power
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
    (by linarith) ex.settings.hl ten
  have length : 2*T+2 ≤ R+11 := by linarith
  have wide : T+1 ≤ R := by linarith
  obtain ⟨au,bv⟩ := prefix_supported (R := R+1) u v ex.shared ex.settings.hc ex.settings.hq
    (by linarith) (by linarith) ex.settings.hl ten
  have size (j : CurvedFace) (x : Space) (h : x ∈ closedBall (0:Space) (1+R)) :
      |⟪x,outward w.Ψ j q⟫| + T ≤ R+11 := by
    have z := abs_real_inner_le_norm x (outward w.Ψ j q)
    unfold outward at z
    rw [norm_neg,(device_inner w).reg.normal_unit,mul_one] at z
    unfold outward
    linarith [mem_closedBall_zero_iff.mp h]
  have cx := plasma_launch ex.shared.inner ex.settings.hl (chargeUnit ε)
  have cy := plasma_launch ex.shared.outer ex.settings.hl (chargeUnit ε)
  have cv := vacuum_launch (chargeUnit ε) L
  have g := single_reading (fun n => meterColumn_integrable (r n) (device_inner w) R T q)
    u cx cy a₀ ten (by linarith) law (bound u pu.le) (column_limit (device_inner w) au wide
      (ex.inner_gap short length (isCompact_closedBall _ _) (size w.i) u))
  have j := single_reading (fun n => meterColumn_integrable (r n) (device_outer w) R T q)
    v cy cv b₀ ten (by linarith) law (bound v pv.le) (column_limit (device_outer w) bv wide
      (ex.outer_gap short length (isCompact_closedBall _ _) (size w.o) v))
  have zero (X Y) : seedImpulse (vacuumSeed (charges (chargeUnit ε))) false X Y 1 = 0 := by
    simp [seedImpulse,vacuumSeed]
  rw [zero,add_zero] at j
  exact ⟨_,g.pair j (sectorSpeed_nonneg p β w.Ψ w.i q) (sectorSpeed_nonneg p γ w.Ψ w.o q)⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
