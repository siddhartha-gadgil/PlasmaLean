/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupUniformRun

/-! # Absolute phase and electric comparison on the actual regularized runs -/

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


def Sampled (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
    (V : ℝ → Cell) (b : Space) (d B : ℝ) :=
  ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 10,
    ZoneClose (ball b d) B ((r.run n).f t) (V t) ∧
    ∀ z ∈ ball b d, ‖(Species.E (r.k n) pt (r.run n).u).val t z‖ ≤ B

theorem actual (bd : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pl : Q ≤ L) (sg : Pulse.Sample.Singular L rate)
    (h : ∀ i, Measurable (rate i)) (N e : ℝ)
    (p : 0 ≤ P.A+10*N) (ref : ReferenceCell a s P 10 L Y V')
    (box : ∀ t ∈ Icc (0:ℝ) 10, Box (P.A+10*N) (V' t)) :
    ∃ Z > 0, ∀ᶠ Λ : ℝ in atTop, ∀ {x : Rel.Kernel.Zone a c 1}
      {y : Rel.Kernel.Zone a c 0.9} {P₀ R tol d J : ℝ} {b : Space} {pt : (0:ℝ) ≤ 10}
      (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol), 0 ≤ tol → d+10 < J →
      (∀ z : Phase, z.1 ∈ ball b J →
        particles x y 1 (scaledInner v Λ) (scaledOuter v Λ) z = value Y 0 z.2) →
      closedBall b (J+1) ⊆ Dilation.back Λ ⁻¹' away v →
      ∀ m : ℕ, Sampled r V' b d (Z*(tol*P.A+(1/2)^m)) := by
  obtain ⟨X,f⟩ := backgrounds bd wall pl sg h P N e
  have j : Benchmark (combined P (s.theta a.p) (s.gain a.p P)) (P.loss+shift P)
      10 (P.A+10*N) L Y V' :=
    ⟨ref.smooth,ref.compact,ref.radial,ref.agrees,ref.ode,box,ref.cap⟩
  obtain ⟨Z,pz,g⟩ := uniform_interior masses_pos (charges e) h sg 10 X p j
    (combined_stable s a.p P)
  refine ⟨Z,pz,?_⟩
  filter_upwards [f] with Λ f x y P₀ R tol d J b pt r ht room hit clear m
  have vv : Tendsto (fun n => (m:ℝ)*(2*r.ε n)) atTop (𝓝 0) := by
    simpa using (r.thin.const_mul 2).const_mul (m:ℝ)
  filter_upwards [f r,vv.eventually (gt_mem_nhds (show (0:ℝ) < J-(d+10) by linarith))]
    with n u h
  have l : closedBall b (J+r.ε n) ⊆ Dilation.back Λ ⁻¹' away v :=
    (closedBall_subset_closedBall (add_le_add le_rfl (r.le n))).trans clear
  have q : Quiet b J 10 (r.k n) (r.run n).u₀ :=
    quiet_free (r.run n).nominal.2.2.1 ((r.run n).nominal.2.2.2 _ _ l) (r.unit n)
  have cut : d+10 ≤ J-m*(2*r.ε n) := by linarith
  have y := g u (r.run n).prepared.2.2 (r.pos n).le (r.unit n) q
    (launch_local r n ht ref hit) (mul_nonneg ht P.hA) m cut
  intro t hs
  have a := y t hs
  have i : ball b d ⊆ ball b (d+10-t) := ball_subset_ball (by linarith [hs.2])
  exact ⟨a.1.mono (fun _ h l => h (i l)),fun _ j => a.2 _ (i j)⟩

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
