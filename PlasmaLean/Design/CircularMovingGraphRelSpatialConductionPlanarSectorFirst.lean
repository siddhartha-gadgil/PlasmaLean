/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorCommon

/-! # Uniform absolute-current control over the first second -/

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

theorem LinearEnvelope.abs_primitive {B : ℝ} {f : ℕ → ℝ → ℝ}
    (a : LinearEnvelope T B f) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ n in atTop, ∀ h ∈ Icc (0:ℝ) T, (∫ t in Ioc 0 h, |f n t|) < B*h^2/2 + δ := by
  have b : LinearEnvelope T B (fun n t => |f n t|) := by
    refine ⟨fun n => (a.finite n).abs,?_⟩
    simpa only [excessAt,abs_abs] using a.excess
  filter_upwards [b.primitive p] with n k t z
  exact (le_abs_self _).trans_lt (k _ z)

theorem uniform_releases {E : ℝ → ℝ → ℝ → Type}
    (good : ∀ {d a b}, E d a b → Prop)
    (seq : ∀ (d a b : ℕ → ℝ) (r : ∀ n, E (d n) (a n) (b n)),
      Tendsto d atTop atTop → (∀ n, 0 < d n) → Tendsto a atTop (𝓝 0) →
      ∀ᶠ n in atTop, good (r n)) :
    ∃ η > (0:ℝ), ∀ᶠ d : ℝ in atTop, ∀ a, |a| ≤ η → ∀ b, ∀ r : E d a b, good r := by
  obtain ⟨_,h⟩ := (uniform_intervals (E:=E) (fun r _ => good r)
    (fun d a b r k p z => .of_forall fun _ => seq d a b r k p z)).exists
  exact h

theorem Prepared.first_second (prep : Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α) :
    ∃ S ≥ (0:ℝ), ∀ {K : ℝ},
      (∀ q ∈ angularBox, |normalFlux w.Ψ w.i q| ≤ K) →
      (∀ q ∈ angularBox, |normalFlux w.Ψ w.o q| ≤ K) →
      ∀ (m : BodyMask w) {ρ : ℝ} (p : SectorProfile ρ) (θ : ℝ) (a : MeridionalForm w),
      ∀ δ > (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ Λ : ℝ in atTop,
      ∀ tol, |tol| ≤ η → ∀ C, ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
        (fun i s => α i/s^3) w.W C Λ tol,
        ∀ t ∈ Icc (0:ℝ) 1,
          (∫ z in Ioc 0 t, |volumeTest Λ (density r z) (m.correction p θ a)|) <
            S*K*t^2 + δ := by
  obtain ⟨B,pB,h⟩ := prep.common_normal_envelopes
    (T:=1) (by constructor <;> norm_num) (by norm_num : (11:ℝ) ≤ 14)
  refine ⟨2*π*B,by positivity,?_⟩
  intro K fi fo m ρ p θ a δ pd
  refine uniform_releases (E:=fun Λ tol C => MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
        (fun i s => α i/s^3) w.W C Λ tol)
    (fun {Λ _ _} r => ∀ t ∈ Icc (0:ℝ) 1,
      (∫ z in Ioc 0 t, |volumeTest Λ (density r z) (m.correction p θ a)|) <
        2*π*B*K*t^2 + δ) ?_
  intro scale amp budget r large pos decay
  have ex := prep.growing (r:=r) large pos decay
  have l := ex.gradient_envelope (T:=1) (by norm_num) pB fi fo
    (fun q => (h ex q).1) (fun q => (h ex q).2) m p θ a
  filter_upwards [l.abs_primitive pd] with n k t ht
  exact (k t ht).trans_eq (by ring)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
