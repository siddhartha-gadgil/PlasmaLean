/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarWinding
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundFamily

/-! # Common controls for the canonical family at large scale -/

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

theorem winding_energy (w : Device τ b) : MemLp w.H 2 volume := by
  rw [w.winding]
  simpa only [inv_one,one_smul] using spatial_mem w.family (one_pos : (0:ℝ) < 1)

/-- The launch and sensor controls in the canonical pulse construction,
including the cutoff used by the planar comparison. -/
structure Prepared (w : Device τ b) (x : Zone w.a c 1) (y : Zone w.a c 0.9)
    (ε : ℝ) (par : Parameters) (P₀ R₀ N Q D L : ℝ)
    (d₀ : 0 ≤ par.A + 10*N) (F : ℝ) (hi : Rel.Collision.A+7000 ≤ F)
    (α : Fin 6 → ℝ) : Prop where
  pe : 0 < ε
  radius : 0 < R₀
  power : ∀ i, 0 ≤ α i
  ql : Q < L
  fl : L ≤ F
  bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D
  large : referenceCap (chargeUnit ε) par.A P₀ D 10 par ≤ L
  settings : SheetRun.Settings (Sensors.radial _ d₀ F hi) par par.A P₀ L c
  shared : Shared x y par.A P₀

variable {r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
      (Sensors.radial _ d₀ F hi) (fun i s => α i/s^3) w.W (budget n) (scale n) (amp n)}

theorem Prepared.growing (a : Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α)
    (large : Tendsto scale atTop atTop) (p : ∀ n, 0 < scale n)
    (vanish : Tendsto amp atTop (𝓝 0)) :
    Growing r α par.A P₀ :=
  ⟨w.cap,a.ql,large,p,vanish,winding_energy w,a.power,rfl,a.fl,a.settings,a.shared⟩

theorem preparation (w : Device τ b) (x : Zone w.a c 1) (y : Zone w.a c 0.9)
    (pe : 0 < ε) :
    ∃ (par : Parameters) (P₀ R₀ N Q D : ℝ) (d₀ : 0 ≤ par.A + 10*N),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ᶠ L : ℝ in atTop, ∃ (C lo u : ℝ) (B : Set Space),
      ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
        Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α ∧
        ∀ᶠ Λ : ℝ in atTop,
          CanonicalAt w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
            (fun i s => α i/s^3) w.W B lo u C Λ := by
  obtain ⟨D,bd⟩ := SheetRun.trace_bound w.wall
  obtain ⟨B,_,_,lo,u,_,_,par,P₀,R₀,N,Q,m,hc,hq,_,_,hr,hn,pq,d₀,v⟩ :=
    ((w.trials x y).2.2 ε pe).2
  refine ⟨par,P₀,R₀,N,Q,D,d₀,?_⟩
  intro α power
  filter_upwards [v α power,eventually_ge_atTop
    (referenceCap (chargeUnit ε) par.A P₀ D 10 par)] with L l large
  obtain ⟨ql,C,j⟩ := l
  refine ⟨C,lo,u,B,?_⟩
  intro F fl hi
  have cfg : SheetRun.Settings (Sensors.radial _ d₀ F hi) par par.A P₀ L c :=
    ⟨hc,hq,pq.trans ql.le,le_add_of_nonneg_right (mul_nonneg (by norm_num) hn),le_rfl,rfl,
      fun z hz => Rel.Transfer.Window.outer_plateau _ d₀ F z
        ((mem_closedBall_zero_iff.mp hz).trans fl)⟩
  exact ⟨⟨pe,hr,power,ql,fl,bd,large,cfg,m⟩,j F fl hi⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
