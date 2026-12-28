/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorBands

/-! # The unsmoothed angular detector on the full nonlinear solution -/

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


variable {A B : Space → Space}

private theorem abs_add_sub_add_le {a b c d X Y : ℝ} (h : |a-b| ≤ X) (k : |c-d| ≤ Y) :
    |a+c-(b+d)| ≤ X+Y := by
  rw [show a+c-(b+d) = a-b+(c-d) by ring]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem Growing.sector_approx (ex : Growing r α M P)
    (c : Continuous A) (k : HasCompactSupport A)
    (i : Tracks w.Ψ w.i B) (o : Tracks w.Ψ w.o B)
    (it : ∀ q, A (movedPoint w.Ψ w.i q) = p.angular β q.2 • B (movedPoint w.Ψ w.i q))
    (ot : ∀ q, A (movedPoint w.Ψ w.o q) = p.angular γ q.2 • B (movedPoint w.Ψ w.o q)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 10,
      |volumeTest (scale n) (density (r n) t) A - sectorSum p β γ (r n) 14 t| < δ := by
  let K := densityCap ε par N L
  have h := (((device_inner w).error_limit c 14).const_mul K).add
    (((device_outer w).error_limit c 14).const_mul K)
  rw [mul_zero,zero_add] at h
  have pos : 0 ≤ (14:ℝ) := by norm_num
  have dh : 0 < δ/2 := half_pos hd
  have v := blur_near w c k (densityCap_nonneg ε par N L) dh
  filter_upwards [ex.growing.eventually v,ex.growing.eventually (bands_disjoint w 14),
    ex.growing.eventually (h.eventually_lt_const dh),
    ex.growing.eventually ((device_inner w).band_compare (C:=K) c pos),
    ex.growing.eventually ((device_outer w).band_compare (C:=K) c pos)] with n a sep b l u t ht
  rw [sector_integral p β γ (r n) c i o it ot]
  have m := density_at (r n) t
  have f := density_le (r n) t
  have j := blur_density (r n) t
  have z := a _ m f (density_off (r n) ht)
  rw [abs_sub_comm,volumeTest_blur (r n) (c.integrable_of_hasCompactSupport k)
    (ex.positive n) sep ht] at z
  have d := abs_add_sub_add_le (l _ j (blur_bound f)) (u _ j (blur_bound f))
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_lt_of_le z d).trans_le (by linarith))

/-- The unit-mass localized reading is independent of sector position and
aperture. The large-device limit is taken for each fixed profile. -/
theorem Growing.sector_reading (ex : Growing r α M P)
    (short : T ∈ Ioo (0:ℝ) 10) (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L) (he : chargeUnit ε ≠ 0)
    (m : BodyMask w) (θ : ℝ) (a : MeridionalForm w) :
    ∃ C : ℝ, ∃ g : ℝ → ℝ,
      Reading T C (launchImpulse w x y (chargeUnit ε) 1 0)
        (fun n t => volumeTest (scale n) (density (r n) t) (m.corrected p θ a)) g := by
  obtain ⟨β,γ,i,o⟩ := m.traces p θ a
  have c := (m.corrected_regular p θ a).continuous
  have k := m.corrected_compact p θ a
  obtain ⟨C,g,u⟩ := ex.sector_columns p β γ short (by norm_num : (11:ℝ) ≤ 14) bd large he
  refine ⟨C,g,u.uniform (fun n => volume_test_integrable (r n) (ex.positive n) c k T) ?_⟩
  intro δ hd
  filter_upwards [ex.sector_approx p β γ c k a.inner a.outer i o hd] with n a t h
  exact a t ⟨h.1,h.2.trans short.2.le⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
