/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPair
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityDevice

/-! # Nonlinear phase and field stability on a single ten-second device -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

/-- All radii and constants used in the bounds are independent of the
size and the individual launch. The bound applies simultaneously in both
cell interiors, outside the causal neighbourhood of the sheets. -/
def Regional (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space) (e : ℝ) : Prop :=
  ∃ (P : Parameters) (P₀ R N Q : ℝ), Mild.Column.Shared x y P.A P₀ ∧
    P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
    ∃ d : 0 ≤ P.A+10*N, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ᶠ L : ℝ in atTop, Q < L ∧ ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∃ D : ℝ, 0 ≤ D ∧ ∃ σ ∈ Ioc (0:ℝ) 1, ∀ᶠ Λ : ℝ in atTop,
      ∃ w u₀, Initialized v H x y e 1 P.A P₀ R Λ w u₀ ∧
      ∀ {amp : ℝ} {w' : Total}, amp ∈ Icc (0:ℝ) σ → Stability.Neutral (charges e) amp w w' →
      ∃ u : CompleteRun v H x y e 10 (by norm_num) P P₀ R N Q L
          (Sensors.radial _ d F hi) (fun i s => α i/s^3) Λ amp, (∀ n, (u.run n).w = w') ∧ Pair u (D*amp^2)

theorem regional (w : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (b : Burn x y v H e 10 (by norm_num)) : Regional x y v H e := by
  obtain ⟨P,P₀,R,N,Q,h,hc,hq,hp,h₀,hr,hn,hQ,d,r⟩ := b
  refine ⟨P,P₀,R,N,Q,h,hc,hq,hp,h₀,hr,hn,hQ,d,?_⟩
  intro α pos
  filter_upwards [r α pos] with L hL
  obtain ⟨ql,hL⟩ := hL
  refine ⟨ql,?_⟩
  intro F fl hi
  have s₀ : Settings (Sensors.radial _ d F hi) P P.A P₀ L c :=
    ⟨hc,hq,hQ.trans ql.le,le_add_of_nonneg_right (mul_nonneg (by norm_num) hn),le_rfl,rfl,
      fun z hz => Transfer.Window.outer_plateau _ d F z
        ((mem_closedBall_zero_iff.mp hz).trans fl)⟩
  obtain ⟨D,pD,stable⟩ := pair w s₀ h e
  obtain ⟨σ,pσ,hσ⟩ := hL F fl hi
  refine ⟨D,pD,σ,pσ,?_⟩
  filter_upwards [hσ,eventually_gt_atTop 0] with Λ hΛ pl
  obtain ⟨w,u₀,init,h⟩ := hΛ
  refine ⟨w,u₀,init,?_⟩
  intro amp w' ha hw
  obtain ⟨u,h⟩ := h ha hw
  exact ⟨u,h,stable u pl⟩

end Stability

open Rel.Kernel

/-- The same device admits the measured pulse and a neighbourhood
controlled in local phase and field energy. Measured gain is asserted
only for the original family. -/
theorem ten_second_regional (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ d : Device τ b, d.TenSeconds ∧
      ∀ {c : ℝ} (x : Zone d.a c 1) (y : Zone d.a c 0.9) (e : ℝ),
        Stability.Regional x y d.v d.H e := by
  obtain ⟨d,h,g⟩ := ten_second_neutral τ b pt pb
  exact ⟨d,h,fun {_} x y e => Stability.regional d.wall (g x y e)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
