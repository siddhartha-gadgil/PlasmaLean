/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureGrowth
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSolution

/-! # One comparison constant up to a fixed terminal time -/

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
  {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}



theorem amplification_mono (q : Fin 6 → ℝ) {A T C K : ℝ} (a : 0 ≤ A) (t : A ≤ T)
    (c : 0 ≤ C) (m : 0 ≤ K) (L : ℝ) :
    amplification q A C K L ≤ amplification q T C K L := by
  have f : 0 ≤ flowCost q L := integral_nonneg fun _ => sq_nonneg _
  have u := a.trans t
  unfold amplification
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*A^2*flowCost q L),
    abs_of_nonneg (by positivity : 0 ≤ 2*T^2*flowCost q L)]
  gcongr

/-- All dynamics and growth constants here depend only on the fixed
kinetic parameters and the reference radial history. -/
structure Benchmark (v : Device τ β) (s : Rel.Transfer.Sensors)
    (P : Parameters) (T L e : ℝ) (Y : Pulse.Exterior.Profile) (V : ℝ → Cell) where
  ref : ReferenceCell v.a s P T L Y V
  m : ℝ
  c : ℝ
  pm : 0 ≤ m
  pc : 0 ≤ c
  control : Cost (combined P (s.theta v.a.p) (s.gain v.a.p P))
    (P.loss+shift P) (charges e) Y L m c

theorem benchmark (e : ℝ) (ref : ReferenceCell v.a s P T L Y V) :
    Nonempty (Benchmark v s P T L e Y V) := by
  obtain ⟨m,c,i,j,f⟩ := residual_cost (Lift.physical L s v.a.p P) (P.loss+shift P)
    (charges e) ref.smooth ref.compact
  exact ⟨⟨ref,m,c,i,j,f⟩⟩

variable (g : Benchmark v s P T L e Y V)

def Benchmark.factor (g : Benchmark v s P T L e Y V) :=
  amplification (charges e) T g.c g.m L

theorem Benchmark.factor_pos (g : Benchmark v s P T L e Y V) : 0 < g.factor :=
  amplification_pos _ _ _ _ _

def Benchmark.rimCost (g : Benchmark v s P T L e Y V) (N A J₀ ε : ℝ) :=
  Departure.ceilingRhs (charges e) A (P.A+A*N) g.c J₀ g.m L ε 0 0

theorem Benchmark.rim_vanish {ε : ℕ → ℝ} (n : Tendsto ε atTop (𝓝 0))
    (N A J₀ : ℝ) : Tendsto (fun i => g.rimCost N A J₀ (ε i)) atTop (𝓝 0) :=
  zero_rim _ _ _ _ _ _ _ n

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
