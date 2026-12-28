/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorMeanLimit

/-! # Cancellation of the full normal polarization through cubic order -/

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


theorem Reading.plus {K P Q : ℝ} {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (u : Reading T C P F f) (v : Reading T K Q G g) :
    Reading T (C+K) (P+Q) (fun n t => F n t + G n t) (fun t => f t + g t) := by
  simpa only [one_mul] using u.pair v zero_le_one zero_le_one

/-- A compact test with purely normal trace and zero signed flux on
each interface contributes no quadratic opening coefficient to the
actual nonlinear current in the large-device limit. -/
theorem Growing.no_normal_reading (ex : Growing r α M P)
    (short : T ∈ Ioo (0:ℝ) 10) (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L)
    {A : Space → Space} {B E : AnglePoint → ℝ}
    (c : Continuous A) (k : HasCompactSupport A)
    (b : Continuous B) (e : Continuous E)
    (i : ∀ q, tubeField w.Ψ w.i A (0,q) = B q • outward w.Ψ w.i q)
    (o : ∀ q, tubeField w.Ψ w.o A (0,q) = E q • outward w.Ψ w.o q)
    (ib : (∫ q, B q ∂angles.prod angles) = 0)
    (oe : (∫ q, E q ∂angles.prod angles) = 0) :
    ∃ C : ℝ, ∃ g, Reading T C 0 (fun n t => volumeTest (scale n) (density (r n) t) A) g := by
  obtain ⟨K,pk,h⟩ := ex.normal_differences short (by norm_num : (11:ℝ) ≤ 14) bd large
  obtain ⟨_,_,u⟩ := no_normal_coefficient (device_inner w) c b i ib short.1 pk (fun q => (h q).1)
  obtain ⟨_,_,v⟩ := no_normal_coefficient (device_outer w) c e o oe short.1 pk (fun q => (h q).2)
  have a := u.plus v
  rw [add_zero] at a
  refine ⟨_,_,a.uniform (fun n => volume_test_integrable (r n) (ex.positive n) c k T) ?_⟩
  intro δ hd
  filter_upwards [ex.volume_faces c k hd] with n l t ht
  exact l _ ⟨ht.1,ht.2.trans short.2.le⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
