/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorPolar
public import PlasmaLean.Design.CircularMovingGraphInteriorSeeds

/-! # Poloidal angle transfer from nearby embedded sections -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.InteriorSeed

private theorem dot_pos {x y u v a : ℝ} (ha : 0 < a)
    (hr : a < √(u^2+v^2)) (d : dist ((x,y) : Plane) (u,v) < a/4) :
    0 < x*u + y*v := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at d
  have h := (Real.lt_sqrt ha.le).mp hr
  have h₁ := pow_lt_pow_left₀ d.1 (abs_nonneg _) (by norm_num : 2 ≠ 0)
  have h₂ := pow_lt_pow_left₀ d.2 (abs_nonneg _) (by norm_num : 2 ≠ 0)
  rw [sq_abs] at h₁ h₂
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg a]

/-- Sup norm closeness to a phase translate of a reference seed retains the physical
poloidal winding, uniformly in the toroidal variable. -/
theorem polar_of_close {p : Poly} (s : InteriorSeed p) {a : ℝ} (ha : 0 < a)
    (rad : ∀ x ∈ s.collar, a < infDist x mirrorAxis) (α : ℝ)
    {B : Space → Space} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (tor : FieldTorus B R z ι)
    (close : ∀ x t, dist ((R x t-1,z x t) : Plane)
      ((s.R (x-α) t-1,s.z (x-α) t) : Plane) < a/4) :
    ∃ Θ, PoloidalAngle R z (fun _ => 1) (fun _ => 0) Θ := by
  obtain ⟨Θ,h⟩ := s.tor.2.2.2.2.2.2.1
  have ref : PoloidalAngle (fun x => s.R (x-α)) (fun x => s.z (x-α))
      (fun _ => 1) (fun _ => 0) (fun x => Θ (x-α)) := by
    refine PoloidalAngle.ofConst (h.continuous.comp
      ((continuous_fst.sub continuous_const).prodMk continuous_snd))
      (fun x => h.polar (x-α)) ?_ (fun x => h.wind_φ (x-α))
    intro x y
    rw [show x + 2*π - α = x-α + 2*π by ring, h.wind_θ]
  apply transfer_polar tor ref
  intro x t
  apply dot_pos ha _ (close x t)
  rw [← PhaseData.radius_eq s.tor]
  exact rad _ (s.contains (mem_range_self (x-α,t)))

end Persist.InteriorSeed
end PlasmaLean.Circular.Construction.Flow
