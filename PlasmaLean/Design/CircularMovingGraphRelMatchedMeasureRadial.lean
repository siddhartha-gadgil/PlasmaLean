/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureRegionMass
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBalancedTen

/-! # Reference histories for the complete balanced pulses -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}
open Rel.Kernel.Local.Reaction
open Rel.Transfer.Sensors (shift)
open Flight MaxwellGroup RelJump
variable {P : Rel.Kernel.Local.Reaction.Parameters} {s : Rel.Transfer.Sensors}
  {P₀ R N Q A B δ : ℝ} {k : MaxwellGroup.Kernel}
  {pw : 0 < w} {pl : 0 < Λ} {p : (0:ℝ) ≤ 10}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


variable (g : Benchmark v s P 10 L e Y V) (a : Profile J x e w Λ Rₘ C K D S)
variable (m : Solution v pw pl e 10 p P P₀ R N Q L s rate a.data.total 10)
open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap

open Pulse.Transport Pulse.Every
open Column.Sheet
open Stability (slabMeasure homogeneous slab_finite homogeneous_lp expanded AtTime CellsClose)
variable {D₀ : Set Space} {U : ℝ → Space → Cell}

open Column SheetRun
open Rel.Transfer (Sensors)
variable {M F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
  {W : Set Space} {S₀ : ℝ → Ray.MatrixField} {b₀ : Family J x e M 10}


abbrev gate (b : Family J x e M 10) {F : ℝ} (hi : Rel.Collision.A+7000 ≤ F) :=
  Sensors.radial _ b.box F hi

theorem vacuum_ref (b : Family J x e M 10) (hi : Rel.Collision.A+7000 ≤ F) (L : ℝ) :
    ReferenceCell v.a (gate b hi) b.P 10 L 0 0 := by
  obtain ⟨src⟩ := b.source F hi
  refine ⟨fun _ => contDiff_const,fun _ => ?_,fun _ _ _ _ _ => rfl,
    fun _ _ => Lp.coeFn_zero ℝ 1 Species.μ, ?_, ?_, ?_⟩
  · exact HasCompactSupport.zero
  · intro t _
    simp only [Pi.zero_apply]
    rw [src.zero]
    filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y j
    rw [j]; simp [dt]
  · exact fun _ _ => box_square (M:=0) ((Lp.coeFn_zero ℝ 1 Species.μ).mono fun _ a => ⟨a.ge,a.le⟩)
  · exact fun _ _ => (Lp.coeFn_zero ℝ 1 Species.μ).mono fun _ e _ => e

/-- One triple of reference histories and growth constants, chosen
before either spatial scale, collar, solution or observation time. -/
structure Radials (b : Family J x e M 10) (y : Zone v.a c 0.9)
    (L : ℝ) {F : ℝ} (hi : Rel.Collision.A+7000 ≤ F) where
  A : ℝ
  R : ℝ
  shared : Shared x y A R
  cfg : Settings (gate b hi) b.P A R L c
  core : Benchmark v (gate b hi) b.P 10 L e (inventory x).profile (inventory x).cell
  shell : Benchmark v (gate b hi) b.P 10 L e (inventory y).profile (inventory y).cell
  vacuum : Benchmark v (gate b hi) b.P 10 L e 0 0

theorem radials (b : Family J x e M 10) (k : Covers b y)
    (l : b.Q < L) (f : L ≤ F) (hi : Rel.Collision.A+7000 ≤ F) :
    Nonempty (Radials b y L hi) := by
  obtain ⟨A,R,h,m,p⟩ := k
  obtain ⟨_,_,c,q,_,_,n,r,_⟩ := b.compatible
  have a : A ≤ b.P.A+10*b.N := m.trans (le_add_of_nonneg_right (by positivity))
  have g : Settings (gate b hi) b.P A R L _ :=
    ⟨c,q,(p.trans r).trans l.le,a,m,rfl,fun _ j =>
      Rel.Transfer.Window.outer_plateau _ _ _ _ ((mem_closedBall_zero_iff.mp j).trans f)⟩
  obtain ⟨i⟩ := benchmark e (g.ref h.inner le_rfl)
  obtain ⟨o⟩ := benchmark e (g.ref h.outer le_rfl)
  obtain ⟨z⟩ := benchmark e (vacuum_ref b hi L)
  exact ⟨⟨A,R,h,g,i,o,z⟩⟩

theorem radial_box {u : ℝ} {z : Zone v.a c u} {A R : ℝ}
    (cfg : Settings (gate b₀ hi) b₀.P A R L c)
    (h : (inventory z).Cover A R) (t : ℝ) (ht : t ∈ Icc 0 10) :
    Box (b₀.P.A + 10*b₀.N) ((inventory z).cell t) :=
  (Box.mono (N:=b₀.P.A + 10*b₀.N) (M:=A) (by
    filter_upwards [(inventory z).cell_ae t] with y j
    rw [j]
    exact h.density t ht y) cfg.bv)

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
