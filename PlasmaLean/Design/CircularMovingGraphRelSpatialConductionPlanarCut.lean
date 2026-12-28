/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarUniform

/-! # Poloidal integral of the actual pointwise leading Lorentz coefficients -/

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

open Vacuum Forms Stress CoilControl CoilControl.SmoothBoundary
open PhaseData CurvedFace Fields.QSRank Design.RationalStellarator
variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {A B : ℝ → ℝ → ℝ}
    {F : Space → Space} {τ b c : ℝ}

variable (w : Device τ b) (x : Zone w.a c 1) (y : Zone w.a c 0.9)
    {α : Fin 6 → ℝ}

abbrev AtPoint (e M P D Z L : ℝ) (par : Parameters) (α : Fin 6 → ℝ) (q : AnglePoint) :=
  Pair x y e M P D Z L par α
    (components w.Ψ w.i w.v.F q)
    (components w.Ψ w.i w.v.G q)
    (components w.Ψ w.o w.v.G q)
    (components w.Ψ w.o (w.H+w.v.correction.Y) q)

def responseAt {q : AnglePoint} (r : AtPoint w x y e M P D Z L par α q) :=
  r.scaled ‖poloidal w.Ψ w.i q‖ ‖poloidal w.Ψ w.o q‖

def coefficient (e : ℝ) (q : AnglePoint) :=
  let X := components w.Ψ w.i w.v.F q
  let Y := components w.Ψ w.i w.v.G q
  let W := components w.Ψ w.o w.v.G q
  let V := components w.Ψ w.o (w.H+w.v.correction.Y) q
  ‖poloidal w.Ψ w.i q‖ * (impulse x e true X Y 1 + impulse y e false X Y 1) +
    ‖poloidal w.Ψ w.o q‖ * impulse y e true W V 1

def AlongCut (e M P D Z L : ℝ) (par : Parameters) (α : Fin 6 → ℝ) (φ : ℝ)
    (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ s ∈ Icc 0 (2*π), ∃ r : AtPoint w x y e M P D Z L par α (s,φ),
    F s = responseAt w x y r

/-- A single cutoff suffices for the whole cut. No continuity of a
choice of nonlinear planar solutions in the poloidal parameter is used. -/
theorem along_exists (m : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (ha : M ≤ par.A) (hz : 0 < Z) (pos : ∀ i, 0 ≤ α i) (e φ : ℝ) :
    ∃ D : ℝ, ∀ L, referenceCap e M P D 10 par ≤ L →
      ∃ F : ℝ → ℝ → ℝ, AlongCut w x y e M P D Z L par α φ F := by
  obtain ⟨D,v⟩ := common_bound w φ
  refine ⟨D,?_⟩
  intro L large
  have run (s : ℝ) (hs : s ∈ Icc 0 (2*π)) :
      Nonempty (AtPoint w x y e M P D Z L par α (s,φ)) :=
    pair_exists m hc hq ha hz large pos (v s hs).1 (v s hs).2
  refine ⟨fun s => if h : s ∈ Icc 0 (2*π)
    then responseAt w x y (Classical.choice (run s h)) else 0,?_⟩
  intro s hs
  exact ⟨Classical.choice (run s hs),dite_eq_left hs⟩

variable {φ : ℝ} {F : ℝ → ℝ → ℝ}

theorem each_limit (m : Shared x y M P) (hz : 0 < Z) (large : referenceCap e M P D 10 par ≤ L)
    (pos : ∀ i, 0 ≤ α i) (f : AlongCut w x y e M P D Z L par α φ F)
    {s : ℝ} (hs : s ∈ Icc 0 (2*π)) :
    Tendsto (F s) (𝓝[>] 0) (𝓝 (coefficient w x y e (s,φ))) := by
  obtain ⟨r,eq⟩ := f s hs
  rw [eq]
  exact r.limit m hz large pos _ _

/-- The order of operations matters. The angular integral is taken
after forming the pointwise right limits. This theorem does not exchange
the limit with an integral of a selected measurable family. -/
theorem cut_limit (m : Shared x y M P) (hz : 0 < Z) (large : referenceCap e M P D 10 par ≤ L)
    (pos : ∀ i, 0 ≤ α i) (f : AlongCut w x y e M P D Z L par α φ F) :
    (∫ s in (0:ℝ)..2*π, limUnder (𝓝[>] 0) (F s)) = launchImpulse w x y e 1 φ := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by positivity : (0:ℝ) ≤ 2*π)] at hs
  exact (each_limit w x y m hz large pos f hs).limUnder_eq

theorem nonzero (m : Shared x y M P) (hz : 0 < Z) (large : referenceCap e M P D 10 par ≤ L)
    (pos : ∀ i, 0 ≤ α i) (f : AlongCut w x y e M P D Z L par α φ F) (he : e ≠ 0) :
    |∫ s in (0:ℝ)..2*π, limUnder (𝓝[>] 0) (F s)| =
      1/4 * total x e * |Stress.meridional (torusMap w.v.R w.v.z) w.v.G φ| ∧
    ∃ s ∈ Icc 0 (2*π), ∀ᶠ h in 𝓝[>] (0:ℝ), F s h ≠ 0 := by
  obtain ⟨eq,n⟩ := launch_nonzero w x y he zero_lt_one φ
  refine ⟨?_,?_⟩
  · rw [cut_limit w x y m hz large pos f,eq,one_pow]
  suffices ∃ s ∈ Icc 0 (2*π), coefficient w x y e (s,φ) ≠ 0 by
    obtain ⟨s,hs,hn⟩ := this
    exact ⟨s,hs,(each_limit w x y m hz large pos f hs).eventually_ne hn⟩
  by_contra! k
  apply n
  refine Eq.trans ?_ (intervalIntegral.integral_zero (a:=0) (b:=2*π) (μ:=volume))
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by positivity : (0:ℝ) ≤ 2*π)] at hs
  exact k s hs

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
