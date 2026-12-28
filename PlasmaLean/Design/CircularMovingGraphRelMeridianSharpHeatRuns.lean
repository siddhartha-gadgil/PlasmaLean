/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSnapshotsUniform
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatNarrow

/-! # One broad detector controls all thinner ones on large devices -/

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
open Conduction.Transit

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


variable {K a₁ a₂ : ℝ}


/-- The widths can be chosen once for all sufficiently large devices,
all centers, offsets and pulse times. The input side involves only the
carrier stock at a fixed positive width at that same instant. -/
theorem Growing.uniform_thinning (ex : Growing r α M P)
    (R : ℝ) (pr : 0 < R) (pα : ∀ i, 0 < α i) :
    ∃ h > (0:ℝ), ∃ u > (0:ℝ), ∀ᶠ n in atTop,
      ∀ (g : Space) (z K : ℝ), ∀ t ∈ Icc (0:ℝ) 10,
      (∫ x in Transit.patch (R+1) z h, carriers ((r n).cells t (x+g))) ≤ h * K →
      ∀ b ∈ Ioc (0:ℝ) u,
        (∫ x in Transit.patch R z b, carriers ((r n).cells t (x+g))) ≤ b * Heat.thinCost R K := by
  have law := ex.law
  subst angle
  obtain ⟨C₀,bd⟩ := ex.bounds
  have sg := (SheetRun.cube_rates ex.power ex.law L).2.2
  obtain ⟨B,_,bc⟩ := CompleteRun.field_ceiling bd w.wall (by norm_num : (0:ℝ) < 10)
    ex.momentum (r 0).run.meas sg par N (chargeUnit ε)
  obtain ⟨N₁,D₁,p₁,_,_,pv⟩ := Spatial.profiles w.a.p par L d₀
  obtain ⟨h,ph,u,pu,j⟩ := Heat.narrow pr pα d₀ p₁ D₁ (‖charges (chargeUnit ε)‖ * (B+B))
  refine ⟨h,ph,u,pu,?_⟩
  filter_upwards [ex.growing.eventually bc,ex.decay.eventually_lt_const zero_lt_one]
    with n cn en g z K t ht broad
  obtain ⟨v⟩ := pv (r n).traces
  have c : Continuous (w.H ∘ Dilation.back (scale n)) :=
    w.field_continuous.comp (by unfold Dilation.back; fun_prop)
  have i : IntegrableOn (w.H ∘ Dilation.back (scale n))
      (ball 0 (scale n * R₀ + 10 + 1)) :=
    (c.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  refine j (r n).run.whole (r n).traces v c.measurable i (r n).run.meas sg ?_ ?_ ht broad
  · intro i
    filter_upwards [cn (r n).run univ] with t y
    exact Heat.acceleration (chargeUnit ε) i y
  intro i
  exact ⟨Heat.initial x y i,Heat.initial_int x y i,Heat.initial_nonneg x y i,
    Heat.initial_mass x y i D₁,Heat.launch_majorant (r n) en.le i⟩

/-- Positive angular diffusivity gives a threshold independent of the
scale and time, down to arbitrarily narrow transverse detectors. -/
theorem Growing.thin_snapshots (ex : Growing r α M P)
    (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L)
    (side : j = w.i ∨ j = w.o) (q : AnglePoint) (a : Admits K (outward w.Ψ j q))
    (R : ℝ) (pr : 0 < R) (pα : ∀ i, 0 < α i) :
    ∃ u > (0:ℝ), ∀ᶠ n in atTop, ∀ z : ℝ, |z| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 10,
      ∀ b ∈ Ioc (0:ℝ) u,
        (∫ x in Transit.patch R z b, carriers ((r n).cells t (x+scale n • movedPoint w.Ψ j q)))
          ≤ b * Heat.thinCost R (snapshotCost (R+1) K) := by
  obtain ⟨h,ph,u,pu,k⟩ := ex.uniform_thinning R pr pα
  refine ⟨u,pu,?_⟩
  filter_upwards [k,ex.snapshots bd large side q a (R+1) ph] with n kn stock z hz t ht
  exact kn _ _ _ _ ht (stock z hz t ht)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
