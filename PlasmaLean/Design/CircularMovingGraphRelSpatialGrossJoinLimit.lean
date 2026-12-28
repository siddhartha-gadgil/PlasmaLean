/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinAction

/-! # Microscopic-action limit for complete spatial histories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Splice
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}

structure Assembled (h : Space → ℝ) (a : ∀ v : S, Segments D y i (g v) v δ)
    (P : Measure (Route S)) : Prop extends Complete h a P where
  represents : Current.Represents D (Windows.flow y i h) P first last trace
  distribution : velocities P first last trace = ∑ v : S, windowVelocities (a v)
  action : Windows.microscopic D y i h - pathAction P ∈ Icc 0 (δ^2 * occupancy D y i h)

theorem Complete.assemble (q : Complete h a P)
    (l : Enclosed D y i) (b : ContDiff ℝ ∞ h) (n : ∀ p, 0 ≤ h p) :
    Assembled h a P :=
  ⟨q,represents q.resolution q.joined l,velocity_distribution q.resolution q.joined,
    pathAction_gap q.resolution q.joined l b n⟩

theorem limit {d : ℕ → ℝ} {T : ℕ → Finset Space} {f : ℕ → Space → Space → ℝ}
    {a : ∀ j, ∀ v : T j, Segments D y i (f j v) v (d j)} {P : ∀ j, Measure (Route (T j))}
    (b : Tendsto d atTop (𝓝 0))
    (r : ∀ j, Assembled h (a j) (P j)) :
    Tendsto (fun j => pathAction (P j)) atTop (𝓝 (Windows.microscopic D y i h)) := by
  have m : Tendsto (fun j => d j^2 * occupancy D y i h) atTop (𝓝 0) := by
    simpa using (b.pow 2).mul_const (occupancy D y i h)
  have k := squeeze_zero (fun j => (r j).action.1) (fun j => (r j).action.2) m
  simpa using (tendsto_const_nhds (x:=Windows.microscopic D y i h)).sub k

end Gross.Splice

namespace Device
open Gross.Splice Gross.Windows Gross.Join Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

variable {frac joules : ℝ}


theorem Record.joined_limit (rec : d.Record p o draw E₀ B₀ Z F r)
    {δ : ℕ → ℝ} (k : ∀ j, 0 < δ j) (b : Tendsto δ atTop (𝓝 0)) :
    ∃ S : ℕ → Finset Space, (∀ j, Cover (S j) (δ j)) ∧
      ∀ (i : Fin 4) (h : Space → ℝ), ContDiff ℝ ∞ h → (∀ q, 0 ≤ h q) →
        ∃ (a : ∀ j, ∀ v : S j, Segments p.E r.system i
            (Gross.Windows.weight (k j) i (S j) h v) v (δ j)) (P : ∀ j, Measure (Route (S j))),
          (∀ j, Assembled h (a j) (P j)) ∧
          Tendsto (fun j => pathAction (P j)) atTop (𝓝 (Gross.Windows.microscopic p.E r.system i h)) := by
  choose S l using fun j => rec.joined (k j)
  refine ⟨S,fun j => (l j).1,?_⟩
  intro i h m n
  choose a P v using fun j => (l j).2 i h m n
  have q (j : ℕ) := (v j).assemble (rec.enclosed i) m n
  exact ⟨a,P,q,Gross.Splice.limit b q⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
