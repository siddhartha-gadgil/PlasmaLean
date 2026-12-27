/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProduct
public import PlasmaLean.Design.CircularMovingGraphRelColumnExtractEnvelope
public import PlasmaLean.Design.CircularMovingGraphRelColumnPrepare

/-! # An auxiliary solution and its approximating sequence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Average (Spacetime)
open Kernel.Local.Reaction Planar


/-- A distributional solution with the physical source on the whole normal
line. The launch has been cut off beyond the central interval. Its driven
Maxwell field has a single Lipschitz representative, bounded independently
of the momentum stop and of the separation of the cuts. -/
structure Solution (T e L C K : ℝ) (d : Calibrated) (par : Parameters)
    (angle : Fin 6 → ℝ → ℝ) (H : ℝ → Space) (v₀ : ℝ → Cell)
    (g : Fin 6 → ℝ × ℝ → Space → ℝ) (Y : Screen) : Prop where
  bounds : Kinetic.Bounds T C L par v₀ g
  tested : ∀ y ∈ Ioo 0 T, Kinetic.Tested y e L d par (fun i p => angle i ‖p‖)
    (Line.electric H (Kinetic.current e L g)) (Line.magnetic H (Kinetic.current e L g)) v₀ g
  lipschitz : ∃ k, LipschitzWith k Y
  identify : ∀ᵐ x ∂Planar.slab T, Y x =
    (Line.electric 0 (Kinetic.current e L g) x,Line.magnetic 0 (Kinetic.current e L g) x)
  controlled : ∀ t ∈ Icc 0 T, ∀ x, ‖Y (t,x)‖ ≤ K

/-- The sequence is retained for estimates that use the approximate phase
densities before the limit. Only its tail is required to attain the full
time interval. -/
structure Realization (T e M P D Z L : ℝ) (d : Calibrated) (par : Parameters)
    (angle : Fin 6 → ℝ → ℝ) (H : ℝ → Space) (l r : Seed (charges e)) where
  pt : 0 < T
  pz : 0 ≤ Z
  b : ℝ
  R : ℝ
  W : ℝ
  span : Z+10+2*T ≤ b
  space : b+T+3+2*(b+1) ≤ R
  wide : (R+T+T+1)+T+2+2*(R+T+T+1) ≤ W
  bd : ∀ y, ‖H y‖ ≤ D
  tangent : ∀ y, H y 2 = 0
  step : ∃ Hm Hp, ∀ y, H y = if y < 0 then Hm else Hp
  measurable : ∀ i, Measurable (angle i)
  sing : Pulse.Sample.Singular L angle
  N : ℝ
  C : ℝ
  s : Transfer.Sensors
  src : Source (charges e) T (par.loss + Transfer.Sensors.shift par) M N P
    (Mild.combined par (s.theta d) (s.gain d par))
  box : M+T*N ≤ s.v.M
  fuel : M ≤ par.A
  fast : s.w.χ = Rel.Transfer.Window.alphaGate
  plateau : ∀ y ∈ closedBall (0:Space) L, s.v.χ y = 1
  x₀ : Total
  v : MemLp (traceField axis W H) 2 volume
  start : Start (charges e) M P R x₀
  launchData : ⇑x₀ =ᵐ[Species.ν] init l r axis R Z
  slab : Slab axis T b W x₀ (RelBackground.coilState v) noField
  δ : ℕ → ℝ
  h : ℕ → ℝ
  k : ℕ → MaxwellGroup.Kernel
  u : ℕ → History T
  f : ℕ → ℝ → Total
  t : ℕ → ℝ
  pd : ∀ n, 0 < δ n
  δlim : Tendsto δ atTop (𝓝 0)
  unit : ∀ n, (k n).UnitAt (h n)
  small : ∀ n, h n ≤ 1
  shrink : Tendsto h atTop (𝓝 0)
  run : ∀ n, Model masses (charges e) masses_pos (k n) pt.le noField axis W
    (par.loss + Transfer.Sensors.shift par + (δ n)⁻¹) M N P R (src.gain measurable (δ n))
    x₀ (RelBackground.coilState v) (u n) (f n)
  stop : ∀ n, Stop (charges e) (E (k n) pt.le (u n)) (R+T) P T L (t n)
  F : Fin 6 → ℕ → Spacetime → Space → ℝ
  z : ℕ → ℕ
  φ : ℕ → ℕ
  g : Fin 6 → Spacetime → Space → ℝ
  Y : Screen
  sample : Pulse.Sample t f T L C (fun _ => 0) s par F z g
  symm : Symmetric T b L g
  mono : StrictMono φ
  conv : TendstoLocallyUniformly
    (fun n => stopField (run ((z ∘ φ) n)).signal (t ((z ∘ φ) n))) Y atTop
  full : ∀ᶠ n in atTop, t ((z ∘ φ) n) = T ∧
    budget (charges e) (E (k ((z ∘ φ) n)) pt.le (u ((z ∘ φ) n))) (R+T) P (t ((z ∘ φ) n)) < L
  solution : Solution T e L C (drivenEnvelope e M P D T par) d par angle H
    (lineLaunch l r Z) (linePhase b g) Y

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
