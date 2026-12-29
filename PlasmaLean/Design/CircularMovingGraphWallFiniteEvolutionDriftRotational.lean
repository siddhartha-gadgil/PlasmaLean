/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftTranslate

/-! # Ampère current and rotational transform in a translated core -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum Interior
namespace Drift

open Stress

variable {μ ι : ℝ} {B : Space → Space} {R z : ℝ → ℝ → ℝ}

theorem iota_rise (h : IotaOnTorus B R z ι) (a : ℝ) :
    IotaOnTorus (fun x => B (x - rise a)) R (raised a z) ι := by
  obtain ⟨t,r,y,Θ,g⟩ := h
  refine ⟨flow_rise t a,r,fun q => y q + a,Θ,g.continuous_R₀,
    g.continuous_z₀.add continuous_const,g.per_R₀,fun x => congrArg (· + a) (g.per_z₀ x),
    g.continuous,?_,g.wind_θ,g.wind_φ⟩
  intro x u
  obtain ⟨d,pd,ex,ey⟩ := g.polar x u
  exact ⟨d,pd,ex,by simpa only [raised,add_sub_add_right_eq_sub] using ey⟩

theorem loop_rise (a φ : ℝ) (R z : ℝ → ℝ → ℝ) :
    poloidalLoop R (raised a z) φ = fun t => poloidalLoop R z φ t + rise a :=
  funext fun _ => cyl_rise ..

theorem current_rise (a φ μ : ℝ) (B : Space → Space) (R z : ℝ → ℝ → ℝ) :
    loopCurrent μ (fun x => B (x - rise a)) R (raised a z) φ = loopCurrent μ B R z φ := by
  simp only [loopCurrent,poloidalCirculation,lineIntegral,loop_rise,deriv_add_const,
    add_sub_cancel_right]

def liftSurface (a : ℝ) (s : SurfaceData) : SurfaceData :=
  ⟨s.R,raised a s.z,s.iota,s.φ₀⟩

theorem family_rise {U : Set SurfaceData} {I m : ℝ}
    (h : EmbeddedCurrentFreeTransform μ B U I m) (a : ℝ) :
    EmbeddedCurrentFreeTransform μ (fun x => B (x - rise a)) (liftSurface a '' U) I m := by
  refine ⟨⟨h.mu0_pos,h.nonempty.image _,h.iotaMin_pos,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact iota_rise (h.torus s hs) a
  · rintro _ ⟨s,hs,rfl⟩
    exact h.loop_R s hs
  · rintro _ ⟨s,hs,rfl⟩
    exact (h.loop_z s hs).add contDiff_const
  · rintro _ ⟨s,hs,rfl⟩ t
    apply ContinuousAt.comp (f := fun x => x - rise a)
    · rw [show (liftSurface a s).loop t = s.loop t + rise a from
        cyl_rise a (s.R t s.φ₀) s.φ₀ (s.z t s.φ₀),add_sub_cancel_right]
      exact h.field_continuous s hs t
    · fun_prop
  · rintro _ ⟨s,hs,rfl⟩
    change |loopCurrent μ _ s.R (raised a s.z) s.φ₀| ≤ _
    rw [current_rise]
    exact h.current_le s hs
  · rintro _ ⟨s,hs,rfl⟩
    exact h.iota_ge s hs
  rintro _ ⟨s,hs,rfl⟩
  exact embedded_rise (h.embedded s hs) a

end Drift
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
