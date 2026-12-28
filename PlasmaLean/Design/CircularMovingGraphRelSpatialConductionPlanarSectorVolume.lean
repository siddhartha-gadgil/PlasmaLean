/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorCone

/-! # Transfer of the signed geometric bound to the unsmoothed nonlinear current -/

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


open Forms Vacuum Design.RationalStellarator Rotation
open scoped NNReal
open PhaseData Fields.QSRank CurvedFace CoilControl.SmoothBoundary
variable {ρ : ℝ} {A B J : Space → Space}
variable {r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
      (Sensors.radial _ d₀ F hi) angle W (budget n) (scale n) (amp n)}

private theorem normal_sum_error {a b c d X Y : ℝ} (h : |a-b| ≤ X) (k : |c-d| ≤ Y) :
    |a+c-(b+d)| ≤ X+Y := by
  rw [show a+c-(b+d) = a-b+(c-d) by ring]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem Growing.volume_faces (ex : Growing r α M P)
    (c : Continuous A) (k : HasCompactSupport A)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 10,
      |volumeTest (scale n) (density (r n) t) A - (faceTest w.Ψ w.i 14 (scale n) (blur (density (r n) t)) A +
        faceTest w.Ψ w.o 14 (scale n) (blur (density (r n) t)) A)| < δ := by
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
  have m := density_at (r n) t
  have f := density_le (r n) t
  have j := blur_density (r n) t
  have z := a _ m f (density_off (r n) ht)
  rw [abs_sub_comm,volumeTest_blur (r n) (c.integrable_of_hasCompactSupport k)
    (ex.positive n) sep ht] at z
  have d := normal_sum_error (l _ j (blur_bound f)) (u _ j (blur_bound f))
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_lt_of_le z d).trans_le (by linarith))


theorem Growing.gradient_envelope (ex : Growing r α M P)
    (ten : T ≤ 10) {K : ℝ} (pc : 0 ≤ C)
    (fi : ∀ q ∈ angularBox, |normalFlux w.Ψ w.i q| ≤ K)
    (fo : ∀ q ∈ angularBox, |normalFlux w.Ψ w.o q| ≤ K)
    (i : ∀ q, LinearEnvelope T C (fun n => normalColumn (r n) 14 w.Ψ w.i q))
    (o : ∀ q, LinearEnvelope T C (fun n => normalColumn (r n) 14 w.Ψ w.o q))
    (m : BodyMask w) (p : SectorProfile ρ) (θ : ℝ) (a : MeridionalForm w) :
    LinearEnvelope T ((2*π)*K*C + (2*π)*K*C)
      (fun n t => volumeTest (scale n) (density (r n) t) (m.correction p θ a)) := by
  obtain ⟨β,u⟩ := m.normal_trace p θ a (device_inner w) (inner_body w) a.zero_inner a.inner
  obtain ⟨γ,v⟩ := m.normal_trace p θ a (device_outer w) (outer_body w) a.zero_outer a.outer
  have ref := m.correction_reference p θ a
  have c := ref.regular.continuous
  have l := face_envelope p β (device_inner w) (fun q => body_axial w.v (inner_body w q))
    fi c u pc i
  have k := face_envelope p γ (device_outer w) (fun q => body_axial w.v (outer_body w q))
    fo c v pc o
  refine (l.add k).uniform
    (fun n => volume_test_integrable (r n) (ex.positive n) c ref.compact T) ?_
  intro δ hd
  filter_upwards [ex.volume_faces c ref.compact hd] with n b t h
  exact b t ⟨h.1,h.2.trans ten⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
