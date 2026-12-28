/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupInterior

/-! # A quiet free electric cone on the prescribed windings -/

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

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

namespace Supremum

open Rel.Transfer.Sensors (shift)
variable {X C C₀ : ℝ}


theorem quiet_free {k : MaxwellGroup.Kernel} {u₀ : MaxwellGroup.State} {ε : ℝ}
    (mag : ∀ᵐ x, u₀ x = magnetic (H x))
    (station : WaveZone.Stationary u₀ b (J+ε)) (unit : k.UnitAt ε) :
    Quiet b J T k u₀ := by
  intro t ht x hx
  have j := station.free_eq le_rfl ht.1
  have h := Pulse.FieldData.local_ae (show localization b (J+ε-t)
      (MaxwellGroup.free t u₀-u₀) = 0 by rw [map_sub,j,sub_self])
  rw [MaxwellGroup.Kernel.observe,← readE.integral_comp_comm (k.observe_int _ _)]
  apply integral_eq_zero_of_ae
  filter_upwards [mag,h] with y m e
  by_cases d : ε ≤ ‖x-y‖
  · rw [unit.radius _ d,zero_smul,map_zero]
    rfl
  have a : y ∈ ball b (J+ε-t) := by
    rw [mem_ball] at hx ⊢
    have i := dist_triangle y x b
    rw [dist_comm y x,dist_eq_norm x y] at i
    linarith
  rw [map_smul,e a,m,RelBackground.read_electric,smul_zero]
  rfl

theorem launch_local (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
    (n : ℕ) (p : 0 ≤ tol)
    (ref : ReferenceCell a s P 10 L Y V')
    (hit : ∀ z : Phase, z.1 ∈ ball b J →
      particles x y 1 (scaledInner v Λ) (scaledOuter v Λ) z = value Y 0 z.2) :
    ZoneClose (ball b J) (tol*P.A) ((r.run n).f 0) (V' 0) := by
  rw [(r.run n).full.initial]
  have d := r.base_at_launch n
  have q : Box P.A (r.run n).base := (r.run n).nominal.1.1.box
  filter_upwards [Measure.ae_ae_of_ae_prod d,Measure.ae_ae_of_ae_prod q,
    Measure.ae_ae_of_ae_prod (r.run n).relative,RelFiber.curry_ae ENNReal.one_ne_top
      (r.run n).w] with x i j k l hx
  filter_upwards [i,j,k,l,ref.agrees 0 (by norm_num)] with y a c f g e
  change atPoint (r.run n).w x y = (r.run n).w (x,y) at g
  have w := a.trans (hit (x,y) hx)
  rw [g,e,← w]
  refine f.1.trans (mul_le_mul_of_nonneg_left ?_ p)
  rw [abs_of_nonneg c.1]
  exact c.2

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
