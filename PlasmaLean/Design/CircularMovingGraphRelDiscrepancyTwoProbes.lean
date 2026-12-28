/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLightSource
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedComponents
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedTensorRay

/-! # Weak Maxwell tests imply the two signed light probes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Maxwell

variable {t R L : ℝ} {a : Space} {D : Set Space}
    {X Y J G : Spacetime → Space} {ρ : Spacetime → ℝ}
    {A B U V : Space → Space} {φ : ℝ × Space → ℝ} {k : Space → ℝ}

variable {m q : Fin 6 → ℝ} {F : Fin 6 → XP → ℝ}
    {p : Retarded.Profile} {b : Symbol}

variable {rate : Fin 6 → ℝ → ℝ} {Q : Slots ℝ} {M : Slots Space}

variable (c : IsCompact D) (s : closedBall a (R+t) ⊆ D)
    (f : FinitePhase t L D F) (pm : ∀ i, 0 < m i)
    (ex : Integrable X (tube t D)) (ey : Integrable Y (tube t D))
    (l : Laws t D X Y (currentOf m q L F) (densityOf q L F) 0 0 U V)

include c s f pm ex ey l

theorem Laws.electric_probe (e : Space) :
    Probe t L a R D F (Retarded.charge m q e) (Retarded.electric m q e)
      (fun x => ⟪U x,e⟫) := by
  intro k h _ b _
  rw [representation c s l.ampere l.faraday l.charge ex ey (current_int f pm q)
    (integrable_zero _ _ _) (density_int f q) h b e]
  simp_rw [electric_moment c f pm q h,flux]

theorem Laws.magnetic_probe (e : Space) :
    Probe t L a R D F 0 (Retarded.magnetic m q e) (fun x => ⟪V x,e⟫) := by
  intro k h _ b _
  have n := l.ampere.neg
  rw [neg_zero] at n
  rw [representation c s l.faraday n l.magnetic ey ex.neg (integrable_zero _ _ _)
    (current_int f pm q).neg (integrable_zero _ _ _) h b e]
  simp_rw [magnetic_moment c f pm q h,flux]

theorem Laws.both (i : IntegrableOn U (ball a R)) (j : IntegrableOn V (ball a R))
    (z : ∀ b, Smooth b → SmoothNormal m b → ∀ k : Space → ℝ, ContDiff ℝ ∞ k → HasCompactSupport k →
        tsupport k ⊆ ball a R → (∀ x, 0 ≤ k x) → Balance t L D m rate F Q M b k) :
    Both t L a R D m q rate F Q M U V := by
  constructor
  · intro v
    exact ⟨i.inner_const (𝕜:=ℝ) (EuclideanSpace.single v 1),
      Laws.electric_probe c s f pm ex ey l _,z _ (electric_smooth pm q _) (electric_normal pm q _)⟩
  intro v
  exact ⟨j.inner_const (𝕜:=ℝ) (EuclideanSpace.single v 1),
    Laws.magnetic_probe c s f pm ex ey l _,z _ (magnetic_smooth pm q _) (magnetic_normal pm q _)⟩

end Maxwell

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
