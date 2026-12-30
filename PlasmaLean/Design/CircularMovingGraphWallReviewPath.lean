/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGenerator
public import PlasmaLean.Design.CircularMovingGraphWallReviewEquality

/-! # Second variation along every material path -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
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
variable {B V : Space → Space} {x : Space}

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)

variable {X Y : Space → Space} {f g : Label} {Φ : ℝ → Space ≃ₜ Space}

namespace Review

variable {Z : Space → Space} {m n : ℝ → ℝ} {Θ : ℝ → Space ≃ₜ Space}

/-- The physical potential energy. The last term is the least squared
vacuum norm on the moving gap. -/
def potential (v : TraceVacuum l j A M G F) (V : Space → Space)
    (Φ : ℝ → Space ≃ₜ Space) (μ p q γ : ℝ) (m : ℝ → ℝ) (r : ℝ) : ℝ :=
  ((∫ x in core v.R v.z, relativeMaterial V (advected v.F Φ r) (concentration Φ r)
      (μ*p) γ r x) +
    (∫ x in core v.S v.w \ core v.R v.z, material V v.G (μ*q) γ r x) + m r)/(2*μ)

theorem potential_congr (v : TraceVacuum l j A M G F) (V : Space → Space) (μ p q γ : ℝ)
    (e : Φ =ᶠ[𝓝 0] Θ) (h : m =ᶠ[𝓝 0] n) :
    potential v V Φ μ p q γ m =ᶠ[𝓝 0] potential v V Θ μ p q γ n := by
  filter_upwards [e,h] with r er hr
  have ec : concentration Φ r = concentration Θ r := by
    funext x
    simp only [concentration,er]
  simp only [potential,advected,ec,er,hr]

include u

/-- Every allowed pair V,Z, every local solution of the prescribed flow and
every choice of the minimum vacuum energy give the same second variation.
No initial-velocity, determinant or domain-preservation hypothesis on the
chosen flow is required. -/
theorem path (pm : 0 < μ) (d : PlasmaMotion i o Ψ f g X Y)
    (cx : ContDiff ℝ 2 X) (cv : ContDiff ℝ 2 V) (s : tsupport V ⊆ W)
    (e : ∀ x ∈ closure (core v.S v.w), V =ᶠ[𝓝 x] Y)
    (cz : ContDiff ℝ 2 Z) (kz : HasCompactSupport Z)
    (eq : ∀ x ∈ closure (core v.R v.z), Z =ᶠ[𝓝 x] X-V)
    (sol : Follows Z Φ)
    (min : ∀ᶠ r in 𝓝 (0:ℝ), MinimumAt W (W \ core v.S v.w) V (H+v.correction.Y) r (m r))
    {T : ShellL2 (W \ core v.S v.w)} (resp : WallResponse v H W g T)
    {γ : ℝ} (pg : 1 < γ) :
    let P := potential v V Φ μ p q γ m
    Tendsto (fun r => 2*(P r - P 0)/r^2) (𝓝[≠] (0:ℝ))
      (𝓝 (wallQuadratic v H i o Ψ W f g X Y T μ γ p q)) := by
  obtain ⟨Θ,⟨_,_,_,a,_,variation⟩,rate⟩ := generator u pm d cx cv s e cz kz eq
  have same := Follows.unique cz kz
    (show Follows Z Θ from ⟨a.start,Eventually.of_forall rate⟩) sol
  obtain ⟨n,_,mn,lim⟩ := (variation T resp γ pg).1
  have h : n =ᶠ[𝓝 0] m := (mn.and min).mono fun _ j => minimum_eq j.1 j.2
  have z := potential_congr v V μ p q γ same h
  apply lim.congr'
  filter_upwards [z.filter_mono nhdsWithin_le_nhds] with r hr
  change 2*(potential v V Θ μ p q γ n r - potential v V Θ μ p q γ n 0)/r^2 = _
  rw [hr,z.self_of_nhds]

end Review

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
